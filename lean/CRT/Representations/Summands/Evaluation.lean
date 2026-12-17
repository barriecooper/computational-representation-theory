module

public import CRT.Representations.Summands.Multiplicity

/-! # Canonical tensor evaluation on the additive closure of orthogonal bricks -/

@[expose] public section
noncomputable section
namespace Incidence.Summands
open LinearMap Module
variable {I : Type} {W X Y : Rep I}

open scoped TensorProduct
variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] (B : T → Rep I)

structure Orthogonal : Prop where
  scalar : ∀ t (f : Hom (B t) (B t)), ∃ c : ℂ, f.val = c • (1 : End ℂ (B t).V)
  disjoint : ∀ s t, s ≠ t → ∀ f : Hom (B s) (B t), f.val = 0

/-- Even a split presentation suffices. Its summands may repeat. -/
structure Presentation (X : Rep I) (J : Type) [Fintype J] where
  tag : J → T
  ins : ∀ j, Hom (B (tag j)) X
  get : ∀ j, Hom X (B (tag j))
  total : ∀ x, ∑ j, (ins j).val ((get j).val x) = x

abbrev Piece (X : Rep I) (t : T) := (B t).V ⊗[ℂ] Hom (B t) X
abbrev Space (X : Rep I) := ∀ t, Piece B X t

def pureAt (X : Rep I) (t : T) := LinearMap.single ℂ (Piece B X) t

def evaluation (X : Rep I) : Space B X →ₗ[ℂ] X.V :=
  ∑ t, (TensorProduct.lift (Hom (B t) X).subtype.flip).comp (LinearMap.proj t)

theorem evaluate (t : T) (x : (B t).V) (f : Hom (B t) X) :
    evaluation B X (pureAt B X t (x ⊗ₜ[ℂ] f)) = f.val x := by
  rw [evaluation,LinearMap.sum_apply,Finset.sum_eq_single t]
  · simp [pureAt]
  · intro s _ h
    simp [pureAt,h]
  · simp

theorem on_pure {Z : Type} [AddCommGroup Z] [Module ℂ Z] (f g : Space B X →ₗ[ℂ] Z)
    (h : ∀ t x y, f (pureAt B X t (x ⊗ₜ[ℂ] y)) = g (pureAt B X t (x ⊗ₜ[ℂ] y))) :
    f = g := by
  apply LinearMap.ext
  intro v
  have e : ∑ t, pureAt B X t (v t) = v := Finset.univ_sum_single v
  rw [← e,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro t _
  induction v t using TensorProduct.inductionOn with
  | tmul x y => exact h t x y
  | add u w a b => rw [map_add,map_add,map_add,a,b]

def post {U : Rep I} (g : Hom X Y) : Hom U X →ₗ[ℂ] Hom U Y where
  toFun f := ⟨_,chain g.property f.property⟩
  map_add' := by intro f k; apply Subtype.ext; exact comp_add _ _ _
  map_smul' := by intro c f; apply Subtype.ext; exact comp_smul _ _ _

omit [Fintype T] in
theorem balance (h : Orthogonal B) (s t : T) (x : (B s).V)
    (u : Hom (B s) (B t)) (v : Hom (B t) X) :
    pureAt B X t (u.val x ⊗ₜ[ℂ] v) = pureAt B X s (x ⊗ₜ[ℂ] post v u) := by
  by_cases e : s = t
  · subst t
    obtain ⟨c,hc⟩ := h.scalar s u
    have a : post v u = c • v := by
      apply Subtype.ext
      change v.val.comp u.val = c • v.val
      ext y
      simp [hc]
    rw [a,hc]
    exact congrArg (pureAt B X s) (TensorProduct.smul_tmul c x v)
  · have z := h.disjoint _ _ e u
    have a : post v u = 0 := by
      apply Subtype.ext
      change v.val.comp u.val = 0
      rw [z,comp_zero]
    simp [a,z]

variable {B}
def expand (A : Presentation B X J) : X.V →ₗ[ℂ] Space B X :=
  ∑ j, (pureAt B X (A.tag j)).comp
    (((TensorProduct.mk ℂ _ _).flip (A.ins j)).comp (A.get j).val)

theorem canonical (h : Orthogonal B) (A : Presentation B X J) :
    Function.Bijective (evaluation B X) := by
  have l : (expand A).comp (evaluation B X) = LinearMap.id := by
    apply on_pure
    intro s x f
    have e : ∑ j, post (A.ins j) (post (A.get j) f) = f := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      apply LinearMap.ext
      intro y
      rw [LinearMap.sum_apply]
      exact A.total (f.val y)
    rw [comp_apply,evaluate,id_apply,expand,LinearMap.sum_apply]
    conv_rhs => rw [← e,TensorProduct.tmul_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact balance B h s _ x (post (A.get j) f) (A.ins j)
  refine ⟨Function.LeftInverse.injective (g := expand A) (fun x => DFunLike.congr_fun l x),?_⟩
  intro x
  refine ⟨expand A x,?_⟩
  rw [expand,LinearMap.sum_apply,map_sum]
  simp only [comp_apply,TensorProduct.mk_apply,flip_apply,evaluate,A.total]

theorem natural (B : T → Rep I) (g : Hom X Y) :
    (evaluation B Y).comp (LinearMap.pi fun t =>
      (TensorProduct.map LinearMap.id (post (U := B t) g)).comp (LinearMap.proj t)) =
    g.val.comp (evaluation B X) := by
  apply on_pure
  intro s x f
  rw [comp_apply,comp_apply,evaluate]
  have a : (LinearMap.pi fun t =>
      (TensorProduct.map LinearMap.id (post (U := B t) g)).comp
        (LinearMap.proj (φ := Piece B X) t)) (pureAt B X s (x ⊗ₜ[ℂ] f)) =
      pureAt B Y s (x ⊗ₜ[ℂ] post g f) := by
    funext t
    by_cases e : t = s
    · subst t; simp [pureAt]
    · simp [pureAt,e]
  rw [a,evaluate]
  rfl

abbrev tensorRep (B : T → Rep I) (X : Rep I) : Rep I where
  V := Space B X
  act i := LinearMap.pi fun t =>
    (TensorProduct.map ((B t).act i) LinearMap.id).comp (LinearMap.proj t)

theorem equivariant (B : T → Rep I) (X : Rep I) :
    evaluation B X ∈ Hom (tensorRep B X) X := by
  intro i
  suffices e : (evaluation B X).comp ((tensorRep B X).act i) =
      (X.act i).comp (evaluation B X) from fun x => DFunLike.congr_fun e x
  apply on_pure
  intro s x f
  have a : (tensorRep B X).act i (pureAt B X s (x ⊗ₜ[ℂ] f)) =
      pureAt B X s ((B s).act i x ⊗ₜ[ℂ] f) := by
    funext t
    by_cases e : t = s
    · subst t; simp [tensorRep,pureAt]
    · simp [tensorRep,pureAt,e]
  rw [comp_apply,a,evaluate,comp_apply,evaluate]
  exact f.property i x

abbrev direct (D : J → Rep I) : Rep I where
  V := ∀ j, (D j).V
  act i := LinearMap.pi fun j => ((D j).act i).comp (LinearMap.proj j)

def standard [DecidableEq J] (D : J → Rep I) : Blocks (direct D) J where
  obj := D
  inc := LinearMap.single ℂ (fun j => (D j).V)
  out := fun j => LinearMap.proj j
  into := by
    intro j i x
    funext k
    by_cases e : k = j
    · subst k; simp [direct]
    · simp [direct,e]
  onto := fun _ _ _ => rfl
  diag := by simp [direct]
  off := by intro j k h x; simp [direct,h]
  total := Finset.univ_sum_single

def present [DecidableEq J] (B : T → Rep I) (l : J → T) :
    Presentation B (direct (B ∘ l)) J where
  tag := l
  ins j := ⟨_,(standard (B ∘ l)).into j⟩
  get j := ⟨_,(standard (B ∘ l)).onto j⟩
  total := (standard (B ∘ l)).total

end Incidence.Summands
