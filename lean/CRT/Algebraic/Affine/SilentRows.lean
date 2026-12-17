module

public import CRT.Algebraic.Affine.BlockIncidence

/-! # What is lost by actually removing silent observations? -/

@[expose] public section
noncomputable section
namespace Incidence.SilentRows
open LinearMap Module
open scoped RealInnerProductSpace
variable {E X : Type} [Fintype E] [AddCommGroup X] [Module ℝ X]
  (p : E → Prop) [DecidablePred p]

abbrev Space (I : Type) [Fintype I] := EuclideanSpace ℝ I

def part : Space E →ₗ[ℝ] Space (Subtype p) where
  toFun y := WithLp.toLp 2 (fun i => y i.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev keep := part (fun i => ¬p i)

def separate : Space E ≃ₗ[ℝ] Space (Subtype p) × Space {i // ¬p i} where
  toLinearMap := (part p).prod (keep p)
  invFun y := WithLp.toLp 2 (fun i => if h : p i then y.1 ⟨i,h⟩ else y.2 ⟨i,h⟩)
  left_inv y := by ext i; simp [part,keep]; split <;> rfl
  right_inv y := by
    apply Prod.ext
    · ext i; exact dite_eq_left i.property
    · ext i; exact dite_eq_right i.property

theorem pairing (x y : Space E) :
    ⟪part p x,part p y⟫ + ⟪keep p x,keep p y⟫ = ⟪x,y⟫ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,PiLp.inner_apply]
  exact Fintype.sum_subtype_add_sum_subtype p (fun i => ⟪x i,y i⟫)

variable (A : X →ₗ[ℝ] Space E) (B : X →ₗ[ℝ] Space {i // ¬p i})
  (silent : ∀ x, part p (A x) = 0) (survive : ∀ x, keep p (A x) = B x)

include silent survive in
theorem harmonic (y : Space E) :
    y ∈ (range A)ᗮ ↔ keep p y ∈ (range B)ᗮ := by
  have e (x : X) : ⟪B x,keep p y⟫ = ⟪A x,y⟫ := by
    simpa only [silent,survive,inner_zero_left,zero_add] using pairing p (A x) y
  rw [Submodule.mem_orthogonal,Submodule.mem_orthogonal]
  constructor
  · rintro h _ ⟨x,rfl⟩
    exact (e x).trans (h _ (mem_range_self _ _))
  · rintro h _ ⟨x,rfl⟩
    exact (e x).symm.trans (h _ (mem_range_self _ _))

/-- The deleted coordinates are arbitrary even within the harmonic space. -/
def split (silent : ∀ x, part p (A x) = 0) (survive : ∀ x, keep p (A x) = B x) :
    (range A)ᗮ ≃ₗ[ℝ] Space (Subtype p) × (range B)ᗮ where
  toFun y := (part p y,⟨keep p y,(harmonic p A B silent survive y).mp y.property⟩)
  invFun y := ⟨(separate p).symm (y.1,y.2.val),by
    apply (harmonic p A B silent survive _).mpr
    have e := congrArg Prod.snd ((separate p).apply_symm_apply (y.1,y.2.val))
    exact (show keep p _ = y.2.val from e).symm ▸ y.2.property⟩
  left_inv y := Subtype.ext ((separate p).symm_apply_apply y.val)
  right_inv y := by
    have e := (separate p).apply_symm_apply (y.1,y.2.val)
    have a := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    exact Prod.ext a (Subtype.ext b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include silent survive in
theorem count : finrank ℝ (range A)ᗮ =
    Fintype.card (Subtype p) + finrank ℝ (range B)ᗮ := by
  rw [(split p A B silent survive).finrank_eq,finrank_prod,finrank_euclideanSpace]

include silent survive in
theorem representatives (y : Space E) :
    part p ((range A)ᗮ.starProjection y) = part p y ∧
    keep p ((range A)ᗮ.starProjection y) = (range B)ᗮ.starProjection (keep p y) := by
  have h := (harmonic p A B silent survive _).mp ((range A)ᗮ.starProjection_apply_mem y)
  obtain ⟨x,e⟩ := (range A).starProjection_apply_mem y
  constructor
  · rw [Submodule.starProjection_orthogonal_val,map_sub,← e,silent,sub_zero]
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal h
  rw [Submodule.orthogonal_orthogonal,Submodule.starProjection_orthogonal_val,
    map_sub,sub_sub_cancel,← e,survive]
  exact mem_range_self _ _

include silent survive in
theorem price (y : Space E) : ‖(range A)ᗮ.starProjection y‖^2 =
    ‖part p y‖^2 + ‖(range B)ᗮ.starProjection (keep p y)‖^2 := by
  obtain ⟨u,v⟩ := representatives p A B silent survive y
  rw [← u,← v,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq,pairing]

end Incidence.SilentRows
