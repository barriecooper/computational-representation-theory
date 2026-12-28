module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import CRT.Algebraic.Observation.NullHub

/-!
# Extending singular realizations

Grow a partial realization without losing any prescribed relations.
A visible radical vector lets us correct a square. In the remaining
case count dimensions in the orthogonal complement.
-/

@[expose] public section
noncomputable section
namespace Incidence.Realization
open Module Submodule LinearMap
variable {V X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  {A : LinearMap.BilinForm ℂ V} {B : LinearMap.BilinForm ℂ X}

/-- Pairings agree on the current domain and precisely the prescribed
relations vanish there. -/
def Fits (A : LinearMap.BilinForm ℂ V) (B : LinearMap.BilinForm ℂ X) (K U : Submodule ℂ V) (F : V →ₗ[ℂ] X) :=
  (∀ u ∈ U, ∀ v ∈ U, B (F u) (F v) = A u v) ∧ (∀ u ∈ U, F u = 0 ↔ u ∈ K)

/-- Dimension bookkeeping before passing to the quotient. -/
theorem imageDim [FiniteDimensional ℂ V] (U : Submodule ℂ V) (F : V →ₗ[ℂ] X) :
    finrank ℂ (U.map F) + finrank ℂ (U ⊓ ker F : Submodule ℂ V) = finrank ℂ U := by
  have e := (F.domRestrict U).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict, ← finrank_map_subtype_eq, map_comap_eq,
    U.range_subtype] at e
  exact e

/-- Descend through a linear observation and extend the readout freely. -/
theorem descend {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (f : V →ₗ[ℂ] X) (g : V →ₗ[ℂ] Y) (h : ker f ≤ ker g) :
    ∃ l : X →ₗ[ℂ] Y, ∀ x, l (f x) = g x := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    f.range_rangeRestrict
  obtain ⟨l,hl⟩ := (g.comp s).exists_extend
  refine ⟨l,fun x => ?_⟩
  have e : f (s (f.rangeRestrict x)) = f x :=
    congrArg Subtype.val (DFunLike.congr_fun hs (f.rangeRestrict x))
  have a := h (show s (f.rangeRestrict x) - x ∈ ker f by rw [mem_ker,map_sub,e,sub_self])
  rw [mem_ker,map_sub,sub_eq_zero] at a
  exact (DFunLike.congr_fun hl (f.rangeRestrict x)).trans a

private theorem polar (s : B.IsSymm) (P : Submodule ℂ X)
    (h : ∀ x ∈ P, B x x = 0) : P ≤ B.orthogonal P := by
  intro x hx y hy
  have a := h (x+y) (P.add_mem hx hy)
  simp only [map_add,LinearMap.add_apply,h x hx,h y hy,s.eq x y] at a
  linear_combination a / 2

variable [FiniteDimensional ℂ X]

private theorem fresh (s : B.IsSymm) (nd : B.Nondegenerate) (P : Submodule ℂ X) (c : ℂ)
    (h : finrank ℂ (P ⊓ B.orthogonal P : Submodule ℂ X) < finrank ℂ (B.orthogonal P))
    (h0 : c = 0 → finrank ℂ (P ⊓ B.orthogonal P : Submodule ℂ X) + 1 <
      finrank ℂ (B.orthogonal P)) :
    ∃ y ∈ B.orthogonal P, y ∉ P ∧ B y y = c := by
  let Q := B.orthogonal P
  obtain ⟨v,hv,a⟩ : ∃ v ∈ Q, B v v ≠ 0 := by
    by_contra! e
    have l := polar s Q e
    rw [show B.orthogonal Q = P from BilinForm.orthogonal_orthogonal nd s.isRefl P] at l
    exact h.not_ge (Submodule.finrank_mono (show Q ≤ P ⊓ Q from le_inf l le_rfl))
  by_cases z : c = 0
  · subst c
    have r := imageDim Q (B v)
    have t := Submodule.finrank_le (Q.map (B v))
    rw [Module.finrank_self] at t
    have u := h0 rfl
    obtain ⟨w,⟨hw,b⟩,d⟩ : ∃ w ∈ Q ⊓ ker (B v), w ∉ P := by
      by_contra! e
      have m := Submodule.finrank_mono (show Q ⊓ ker (B v) ≤ P ⊓ Q from
        le_inf (fun _ hx => e _ hx) inf_le_left)
      change finrank ℂ (P ⊓ Q : Submodule ℂ X) + 1 < finrank ℂ Q at u
      omega
    change B v w = 0 at b
    obtain ⟨l,hl⟩ := IsAlgClosed.exists_pow_nat_eq (-B w w / B v v) (n := 2) (by decide)
    refine ⟨w + l • v,Q.add_mem hw (Q.smul_mem l hv),?_,?_⟩
    · intro e
      have g := hv _ e
      rw [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,s.eq w v,b,zero_add] at g
      have := (mul_eq_zero.mp g).resolve_right a
      exact d (by simpa [this] using e)
    · simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,s.eq w v,b]
      linear_combination (eq_div_iff a).mp hl
  obtain ⟨l,hl⟩ := IsAlgClosed.exists_pow_nat_eq (c / B v v) (n := 2) (by decide)
  have e : B (l • v) (l • v) = c := by
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    linear_combination (eq_div_iff a).mp hl
  have g := Q.smul_mem l hv
  exact ⟨_,g,fun m => z (e.symm.trans (g _ m)),e⟩

variable {K U : Submodule ℂ V} {F : V →ₗ[ℂ] X}

private theorem partner (s : A.IsSymm) (t : B.IsSymm) (nd : B.Nondegenerate)
    (f : Fits A B K U F) (ka : K ≤ ker A) {u : V} (hu : u ∈ U)
    (o : u ∈ A.orthogonal U) (x : V) (e : A u x ≠ 0) :
    ∃ y ∉ U.map F, B y y = A x x ∧ ∀ v ∈ U, B y (F v) = A x v := by
  obtain ⟨l,hl⟩ := descend (F.domRestrict U) ((A x).domRestrict U) (by
    intro v hv
    change A x v.val = 0
    rw [s.eq]
    exact DFunLike.congr_fun (mem_ker.mp (ka ((f.2 v v.property).mp hv))) x)
  obtain ⟨z,hz⟩ := (B.toDual nd).surjective l
  have p (v) (hv : v ∈ U) : B z (F v) = A x v :=
    (DFunLike.congr_fun hz (F v)).trans (hl ⟨v,hv⟩)
  let a := (A x x - B z z) / (2 * A u x)
  have g (v) (hv : v ∈ U) : B (z + a • F u) (F v) = A x v := by
    rw [map_add,LinearMap.add_apply,p v hv,map_smul,LinearMap.smul_apply,f.1 u hu v hv,s.eq u v,o v hv,
      smul_zero,add_zero]
  refine ⟨z + a • F u,?_,?_,g⟩
  · rintro ⟨v,hv,h⟩
    have b := g u hu
    rw [← h,f.1 v hv u hu,o v hv,s.eq x u] at b
    exact e b.symm
  · simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,t.eq (F u) z,
      p u hu,s.eq x u,f.1 u hu u hu,o u hu,a]
    field_simp [e]
    ring

variable [FiniteDimensional ℂ V]

private theorem nextVector (s : A.IsSymm) (t : B.IsSymm) (nd : B.Nondegenerate)
    (f : Fits A B K U F) (ka : K ≤ ker A) (ku : K ≤ U) (small : U ≠ ⊤)
    (size : finrank ℂ V + finrank ℂ (ker A) ≤ finrank ℂ X + 2 * finrank ℂ K) :
    ∃ x ∉ U, ∃ y ∉ U.map F, B y y = A x x ∧ ∀ v ∈ U, B y (F v) = A x v := by
  by_cases l : U ⊓ A.orthogonal U ≤ ker A
  swap
  · obtain ⟨u,⟨hu,o⟩,h⟩ := Set.not_subset.mp l
    obtain ⟨x,e⟩ : ∃ x, A u x ≠ 0 := by
      by_contra! g
      exact h (mem_ker.mpr (LinearMap.ext g))
    exact ⟨x,fun hx => e ((s.eq u x).trans (o x hx)),partner s t nd f ka hu o x e⟩
  let R := U ⊓ ker A
  let P := U.map F
  have r : U ⊓ A.orthogonal U = R :=
    le_antisymm (le_inf inf_le_left l) (le_inf inf_le_left (fun v hv u _ =>
      (s.eq u v).trans (DFunLike.congr_fun (mem_ker.mp hv.2) u)))
  have q := BilinForm.finrank_add_finrank_orthogonal' (B := A) U
  have j := finrank_sup_add_finrank_inf_eq U (A.orthogonal U)
  rw [r] at j
  have all : U ⊔ A.orthogonal U = ⊤ := eq_top_of_finrank_eq (by
    change finrank ℂ U + _ = _ + finrank ℂ R at q
    omega)
  obtain ⟨x,hx,out⟩ : ∃ x ∈ A.orthogonal U, x ∉ U := by
    by_contra! e
    exact small ((sup_eq_left.mpr (show A.orthogonal U ≤ U from fun _ a => e _ a)).symm.trans all)
  have dim (T : Submodule ℂ V) (a : K ≤ T) (b : T ≤ U) :
      finrank ℂ (T.map F) + finrank ℂ K = finrank ℂ T := by
    have eq : T ⊓ ker F = K := le_antisymm (fun u h => (f.2 u (b h.1)).mp h.2)
      (fun u h => ⟨a h,(f.2 u (ku h)).mpr h⟩)
    have d := imageDim T F
    rw [eq] at d
    exact d
  have loss : P ⊓ B.orthogonal P ≤ R.map F := by
    rintro _ ⟨⟨u,hu,rfl⟩,b⟩
    exact ⟨u,⟨hu,l ⟨hu,fun v hv => (f.1 v hv u hu).symm.trans
      (b _ ⟨v,hv,rfl⟩)⟩⟩,rfl⟩
  have m := Submodule.finrank_mono loss
  have du := dim U ku le_rfl
  have dr := dim R (le_inf ku ka) inf_le_left
  have dp := BilinForm.finrank_add_finrank_orthogonal' (B := B) P
  rw [nd.ker_eq_bot,inf_bot_eq,finrank_bot,add_zero] at dp
  have lt := Submodule.finrank_lt small
  have le := Submodule.finrank_mono (show R ≤ ker A from inf_le_right)
  change finrank ℂ P + _ = _ at du
  by_cases h : ∃ w ∈ A.orthogonal U, A w w ≠ 0
  · obtain ⟨w,hw,e⟩ := h
    obtain ⟨y,hy,g,a⟩ := fresh t nd P (A w w) (by omega) (fun z => (e z).elim)
    exact ⟨w,fun b => e (hw _ b),y,g,a,fun v hv => by
      rw [t.eq,hy _ ⟨v,hv,rfl⟩,s.eq w v,hw v hv]⟩
  push Not at h
  have b : x ∈ ker A := by
    apply mem_ker.mpr
    apply LinearMap.ext
    intro v
    obtain ⟨u,hu,w,hw,rfl⟩ := mem_sup.mp (show v ∈ U ⊔ A.orthogonal U by rw [all]; trivial)
    rw [map_add,s.eq x u,hx u hu,polar s _ h hw x hx,zero_add]
    rfl
  have lr := Submodule.finrank_lt_finrank_of_lt (show R < ker A from
    lt_of_le_not_ge inf_le_right (fun a => out (a b).1))
  obtain ⟨y,hy,g,a⟩ := fresh t nd P (A x x) (by omega) (by intro; omega)
  exact ⟨x,out,y,g,a,fun v hv => by rw [t.eq,hy _ ⟨v,hv,rfl⟩,s.eq x v,hx v hv]⟩

/-- Extend a partial Gram representation keeping its actual relations.
No nondegeneracy of the source or of the prescribed overlap is needed. -/
theorem grow (s : A.IsSymm) (t : B.IsSymm) (nd : B.Nondegenerate)
    (ka : K ≤ ker A)
    (size : finrank ℂ V + finrank ℂ (ker A) ≤ finrank ℂ X + 2 * finrank ℂ K)
    {U : Submodule ℂ V} {F : V →ₗ[ℂ] X} (f : Fits A B K U F) :
    ∃ G, Fits A B K ⊤ G ∧ ∀ u ∈ U, G u = F u := by
  by_cases small : U = ⊤
  · exact ⟨F,small ▸ f,fun _ _ => rfl⟩
  obtain ⟨x,out,y,sq,pr,rel⟩ : ∃ x ∉ U, ∃ y, B y y = A x x ∧
      (∀ v ∈ U, B y (F v) = A x v) ∧
      (∀ v ∈ U, ∀ a : ℂ, F v + a • y = 0 ↔ v + a • x ∈ K) := by
    by_cases ku : K ≤ U
    · obtain ⟨x,out,y,g,sq,pr⟩ := nextVector s t nd f ka ku small size
      refine ⟨x,out,y,sq,pr,fun v hv a => ?_⟩
      by_cases z : a = 0
      · simpa [z] using f.2 v hv
      constructor
      · intro e
        apply False.elim
        apply g
        refine ⟨(-a⁻¹) • v,U.smul_mem _ hv,?_⟩
        rw [map_smul,eq_neg_of_add_eq_zero_left e,neg_smul,smul_neg,neg_neg,
          inv_smul_smul₀ z]
      · intro e
        exact (out ((U.smul_mem_iff z).mp ((U.add_mem_iff_right hv).mp (ku e)))).elim
    obtain ⟨x,hx,out⟩ := Set.not_subset.mp ku
    have a := mem_ker.mp (ka hx)
    refine ⟨x,out,0,by simp [a],fun _ _ => by simp [a],fun v hv l => ?_⟩
    simp only [smul_zero,add_zero,f.2 v hv,K.add_mem_iff_left (K.smul_mem l hx)]
  obtain ⟨G,hG,gx⟩ := (F.domRestrict U).exists_extend_of_notMem out y
  have e (u) (hu : u ∈ U) : G u = F u := DFunLike.congr_fun hG ⟨u,hu⟩
  let T := U ⊔ ℂ ∙ x
  have a : Fits A B K T G := by
    constructor
    · intro u hu v hv
      obtain ⟨p,hp,w,hw,rfl⟩ := mem_sup.mp hu
      obtain ⟨l,rfl⟩ := mem_span_singleton.mp hw
      obtain ⟨q,hq,w,hw,rfl⟩ := mem_sup.mp hv
      obtain ⟨m,rfl⟩ := mem_span_singleton.mp hw
      simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,e p hp,e q hq,
        gx,f.1 p hp q hq,t.eq (F p) y,s.eq p x,sq,pr p hp,pr q hq]
    · intro u hu
      obtain ⟨p,hp,w,hw,rfl⟩ := mem_sup.mp hu
      obtain ⟨l,rfl⟩ := mem_span_singleton.mp hw
      rw [map_add,map_smul,gx,e p hp,rel p hp]
  obtain ⟨H,b,c⟩ := grow s t nd ka size a
  exact ⟨H,b,fun u hu => (c u (Submodule.mem_sup_left hu)).trans (e u hu)⟩
termination_by finrank ℂ V - finrank ℂ U
decreasing_by
  have lt := Submodule.finrank_lt_finrank_of_lt (show U < T from
    lt_of_le_not_ge le_sup_left (fun h => out (h (Submodule.mem_sup_right (mem_span_singleton_self x)))))
  have b := Submodule.finrank_le T
  change finrank ℂ V - finrank ℂ T < finrank ℂ V - finrank ℂ U
  omega

/-- A full realization needs a dual dimension for each surviving
radical dimension in addition to its own image. -/
theorem necessary (s : A.IsSymm) (nd : B.Nondegenerate) (f : Fits A B K ⊤ F) :
    K ≤ ker A ∧ finrank ℂ V + finrank ℂ (ker A) ≤ finrank ℂ X + 2 * finrank ℂ K := by
  have k : ker F = K := Submodule.ext fun v => f.2 v trivial
  have ka : K ≤ ker A := by
    intro v hv
    apply mem_ker.mpr
    apply LinearMap.ext
    intro w
    rw [← f.1 v trivial w trivial,(f.2 v trivial).mpr hv,map_zero]
    rfl
  refine ⟨ka,?_⟩
  have m : (ker A).map F ≤ B.orthogonal (LinearMap.range F) := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,rfl⟩
    rw [f.1 v trivial u trivial,s.eq v u]
    exact DFunLike.congr_fun (mem_ker.mp hu) v
  have r := imageDim (ker A) F
  rw [k,inf_eq_right.mpr ka] at r
  have t := F.finrank_range_add_finrank_ker
  rw [k] at t
  have d := BilinForm.finrank_add_finrank_orthogonal' (B := B) (LinearMap.range F)
  rw [nd.ker_eq_bot,inf_bot_eq,finrank_bot,add_zero] at d
  have l := Submodule.finrank_mono m
  omega

end Incidence.Realization
