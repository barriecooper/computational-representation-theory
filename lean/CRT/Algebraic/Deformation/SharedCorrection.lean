module

public import CRT.Algebraic.Deformation.Correction
public import CRT.Algebraic.Deformation.SectionTransport
public import CRT.Algebraic.Deformation.SectionCocycle

/-!
# The part of a section obstruction invisible on the generators

Use `refined` after checking individual feasibility, or `location`
for two generators. The correction is subtracted from the initial
section. The represented algebra has its own, stronger individual test.
-/

@[expose] public section
noncomputable section
namespace Incidence.Extension.Sequence
open LinearMap Correction
variable {K I N E Q : Type} [Field K] [AddCommGroup N] [Module K N]
  [AddCommGroup E] [Module K E] [AddCommGroup Q] [Module K Q]

section Family
variable (S : Sequence K I N E Q)

/-- A separate right inverse for each named generator only. -/
def Local : Prop := ∀ i, ∃ s : Q →ₗ[K] E, (∀ q, S.π (s q) = q) ∧ Commutes (S.act i) s

/-- Algebra-wise separate solvability includes the generators. -/
theorem local_of_separate (h : Separate S.π S.act) : S.Local :=
  fun i => h _ (Algebra.subset_adjoin ⟨i,rfl⟩)

/-- One simultaneous solution automatically respects every represented word. -/
theorem all_common : Common S.π S.act ↔ ∃ s : Q →ₗ[K] E, (∀ q, S.π (s q) = q) ∧
    ∀ b ∈ S.algebra, Commutes b s := by
  constructor
  · rintro ⟨s,hs,h⟩
    exact ⟨s,hs,generated h⟩
  · rintro ⟨s,hs,h⟩
    exact ⟨s,hs,fun i => h _ (Algebra.subset_adjoin ⟨i,rfl⟩)⟩

/-- A correction solves the error equation exactly when subtraction
of its inclusion produces an intertwining lift. -/
theorem corrects {s : Q →ₗ[K] E} (hs : ∀ q, S.π (s q) = q) (i : I) (x : Q →ₗ[K] N) :
    S.boundary x i = S.error s i ↔ Commutes (S.act i) (s - S.inc.comp x) := by
  rw [LinearMap.ext_iff]
  apply forall_congr'
  intro q
  rw [← S.mono.eq_iff, S.factor hs]
  change S.inc (S.lower i (x q) - x ((S.act i).2 q)) = _ ↔
    (S.act i).1 (s q - S.inc (x q)) = s ((S.act i).2 q) - S.inc (x ((S.act i).2 q))
  rw [map_sub, ← S.left, map_sub]
  constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢ <;>
    refine Eq.trans ?_ ((congrArg Neg.neg h).trans neg_zero) <;> abel

/-- Membership of one error in the corresponding range is equivalent
to splitting for that operator, independently of the initial lift. -/
theorem feasible_iff {s : Q →ₗ[K] E} (hs : ∀ q, S.π (s q) = q) (i : I) :
    S.error s i ∈ (row S.boundary i).range ↔
      ∃ t : Q →ₗ[K] E, (∀ q, S.π (t q) = q) ∧ Commutes (S.act i) t := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨s - S.inc.comp x,fun q => by simp [hs,S.zero_inc],(S.corrects hs i x).mp h⟩
  · rintro ⟨t,ht,h⟩
    obtain ⟨x,e⟩ := S.difference hs ht
    have z : S.error t i = 0 := by
      ext q
      apply S.mono
      change S.inc (S.error t i q) = S.inc 0
      rw [S.factor ht,h q,sub_self,map_zero]
    exact ⟨x,by change S.boundary x i = _; simpa only [Pi.sub_apply,z,sub_zero] using congrFun e i⟩

/-- Refine the section error by retaining the individual feasibility proofs. -/
def datum (h : S.Local) {s : Q →ₗ[K] E} (hs : ∀ q, S.π (s q) = q) : Feasible S.boundary :=
  fun i => ⟨S.error s i,(S.feasible_iff hs i).mpr (h i)⟩

/-- The canonical componentwise invisible obstruction. -/
def refined (h : S.Local) : Gap S.boundary :=
  (joint S.boundary).range.mkQ (S.datum h S.lift_eq)

/-- Forgetting the feasibility proofs recovers the original class. -/
theorem image (h : S.Local) : includeGap S.boundary (S.refined h) = S.obstruction := rfl

/-- Every right inverse represents the same refined class. -/
theorem refined_eq (h : S.Local) {s : Q →ₗ[K] E} (hs : ∀ q, S.π (s q) = q) :
    (joint S.boundary).range.mkQ (S.datum h hs) = S.refined h := by
  apply Correction.injective
  exact S.independent hs

/-- A common section exists exactly when the refined class is zero. -/
theorem refined_zero (h : S.Local) : S.refined h = 0 ↔ Common S.π S.act := by
  rw [← S.vanishes, ← S.image h, map_eq_zero_iff _ (Correction.injective _)]

/-- Averaging applies to genuine actions of the same finite group on
both spaces when its order is nonzero in the field. -/
theorem averaged [Group I] [Fintype I] (ρ : I →* Module.End K E) (σ : I →* Module.End K Q)
    (unit : (Fintype.card I : K) ≠ 0) (e : ∀ i, S.act i = (ρ i, σ i)) :
    ∃ h : S.Local, S.refined h = 0 := by
  obtain ⟨s,r,c⟩ := Incidence.Gluing.average_section ρ σ unit S.π S.onto (by
    intro i x
    simpa only [e] using S.right i x)
  have a : Common S.π S.act := ⟨s,r,fun i => by rw [e]; exact fun q => (c i q).symm⟩
  exact ⟨S.local_of_separate a.separate,(S.refined_zero _).mpr a⟩

end Family

section Two
variable (S : Sequence K Bool N E Q)

/-- Source-side class on the space of corrections from Q to N. -/
def location (h : S.Local) := Correction.difference S.boundary (S.refined h)

/-- Compute the class with any starting lift and any two correcting maps. -/
theorem location_eq (h : S.Local) {s : Q →ₗ[K] E} (hs : ∀ q, S.π (s q) = q)
    {x y : Q →ₗ[K] N} (hx : S.boundary x false = S.error s false)
    (hy : S.boundary y true = S.error s true) :
    S.location h = (freedom S.boundary).mkQ (x-y) := by
  rw [location,← S.refined_eq h hs]
  exact difference_apply S.boundary _ hx hy

/-- Vanishing for this particular datum is equivalent to a common lift. -/
theorem location_zero (h : S.Local) : S.location h = 0 ↔ Common S.π S.act := by
  rw [location,LinearEquiv.map_eq_zero_iff,S.refined_zero]

/-- Spanning suffices for every locally soluble problem on these two rows. -/
theorem glue (h : S.Local) (e : freedom S.boundary = ⊤) : Common S.π S.act :=
  (S.refined_zero h).mp ((spanning _).mpr e _)

end Two
end Incidence.Extension.Sequence
