module

public import CRT.Algebraic.Deformation.CommonSection

/-! # Product rule, relation compatibility and comparison of extension classes -/

@[expose] public section
noncomputable section
namespace Incidence.Extension.Sequence
open LinearMap
variable {K I N E Q : Type} [Field K] [AddCommGroup N] [Module K N]
  [AddCommGroup E] [Module K E] [AddCommGroup Q] [Module K Q]
  (S : Sequence K I N E Q)

abbrev algebra := Algebra.adjoin K (Set.range S.act)

theorem projects (x : Pair K E Q) (m : x ∈ S.algebra) (e : E) :
    S.π (x.1 e) = x.2 (S.π e) := by
  induction m using Algebra.adjoin_induction generalizing e with
  | mem _ h => obtain ⟨i,rfl⟩ := h; exact S.right i e
  | algebraMap c => exact map_smul _ c _
  | add x y _ _ h k =>
    change S.π (x.1 e + y.1 e) = _
    rw [map_add,h,k]; rfl
  | mul x y _ _ h k => exact (h _).trans (congrArg x.2 (k e))

def restrict (x : Pair K E Q) := S.back.comp (x.1.comp S.inc)

theorem restrict_eq (x : Pair K E Q) (m : x ∈ S.algebra) (n : N) :
    S.inc (S.restrict x n) = x.1 (S.inc n) :=
  S.recover (x := x.1 (S.inc n)) (by rw [S.projects x m,S.zero_inc,map_zero])

/-- A linear function of the actual paired operator, so every relation in
the represented algebra holds on these off-diagonal blocks as well. -/
def cocycle : S.algebra →ₗ[K] (Q →ₗ[K] N) where
  toFun x := S.back.comp ((x.val.1.comp S.lift) - S.lift.comp x.val.2)
  map_add' x y := by
    ext q
    change S.back ((x.val.1 (S.lift q) + y.val.1 (S.lift q)) -
      S.lift (x.val.2 q + y.val.2 q)) = _
    simp
    abel
  map_smul' c x := by
    ext q
    change S.back (c • x.val.1 (S.lift q) - S.lift (c • x.val.2 q)) = _
    simp [smul_sub]

theorem block (x : S.algebra) (q : Q) :
    S.inc (S.cocycle x q) = x.val.1 (S.lift q) - S.lift (x.val.2 q) :=
  S.recover (x := x.val.1 (S.lift q) - S.lift (x.val.2 q))
    (by rw [map_sub,S.projects _ x.property,S.lift_eq,S.lift_eq,sub_self])

theorem product_rule (x y : S.algebra) (q : Q) :
    S.cocycle (x*y) q = S.restrict x.val (S.cocycle y q) + S.cocycle x (y.val.2 q) := by
  apply S.mono
  rw [map_add,S.restrict_eq _ x.property,S.block,S.block,S.block,map_sub]
  change x.val.1 (y.val.1 (S.lift q)) - S.lift (x.val.2 (y.val.2 q)) = _
  abel

theorem generator (i : I) :
    S.cocycle ⟨S.act i,Algebra.subset_adjoin ⟨i,rfl⟩⟩ = S.error S.lift i := rfl

section Maps
variable {N' E' Q' : Type} [AddCommGroup N'] [Module K N'] [AddCommGroup E'] [Module K E']
  [AddCommGroup Q'] [Module K Q'] (T : Sequence K I N' E' Q')

/-- Common target for pushing forward on N or pulling back on Q. -/
def mixed : (Q →ₗ[K] N') →ₗ[K] (I → Q →ₗ[K] N') where
  toFun h i := (T.lower i).comp h - h.comp (S.act i).2
  map_add' h k := by ext; simp; abel
  map_smul' c h := by ext; simp [smul_sub]

/-- A map of sequences need not be invertible. Push and pull of their
extension representatives agree modulo one mixed coboundary. -/
theorem natural (n : N →ₗ[K] N') (m : E →ₗ[K] E') (r : Q →ₗ[K] Q')
    (left : ∀ v, m (S.inc v) = T.inc (n v)) (right : ∀ x, T.π (m x) = r (S.π x))
    (middle : ∀ i x, m ((S.act i).1 x) = (T.act i).1 (m x))
    (base : ∀ i x, r ((S.act i).2 x) = (T.act i).2 (r x)) :
    (range (S.mixed T)).mkQ (fun i => n.comp (S.error S.lift i)) =
    (range (S.mixed T)).mkQ (fun i => (T.error T.lift i).comp r) := by
  let h := T.back.comp (m.comp S.lift - T.lift.comp r)
  have eq (q) : T.inc (h q) = m (S.lift q) - T.lift (r q) :=
    T.recover (x := m (S.lift q) - T.lift (r q)) (by rw [map_sub,right,S.lift_eq,T.lift_eq,sub_self])
  rw [← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  refine ⟨h,?_⟩
  ext i q
  apply T.mono
  change T.inc (T.lower i (h q) - h ((S.act i).2 q)) =
    T.inc (n (S.error S.lift i q) - T.error T.lift i (r q))
  rw [map_sub,map_sub,← T.left,eq,eq,← left,S.factor S.lift_eq,T.factor T.lift_eq,
    map_sub,map_sub,middle,base]
  abel

end Maps
end Incidence.Extension.Sequence

namespace Incidence.Extension.Sequence
open BilinearTensor Module
variable {I N E Q : Type} [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup Q] [Module ℂ Q]
  (S : Sequence ℂ I N E Q)

/-- The separate test is exactly the entire family of one-operator
reflection tests, including all scalar shifts and all words. -/
theorem separate_iff : Separate S.π S.act ↔ ∀ x ∈ S.algebra,
    ReflectsDepth (S.restrict x) x.1 S.inc (finrank ℂ N) := by
  have iff (x) (m : x ∈ S.algebra) := extension_section_iff
    (S.restrict x) x.1 S.inc x.2 S.π (S.restrict_eq x m) (S.projects x m)
    S.mono S.onto S.exactness.symm
  constructor
  · intro h x m
    obtain ⟨s,r,c⟩ := h x m
    exact (iff x m).mpr ⟨s,fun q => (c q).symm,r⟩
  · intro h x m
    obtain ⟨s,c,r⟩ := (iff x m).mp (h x m)
    exact ⟨s,r,fun q => (c q).symm⟩

end Incidence.Extension.Sequence
