module

public import CRT.Representations.Diagrams.CubicLift
public import CRT.Representations.Diagrams.Moving
public import CRT.Representations.Diagrams.Completeness

/-! # Changing compression in one fixed diagram language

The two cubic polars use the same labels at every parameter. At zero an
entire state line belongs to the largest proper ideal. No nonzero member
of that line admits an invisible first-order correction.
-/

@[expose] public section
noncomputable section
namespace Incidence.Diagrams.Cubic

/-- An actual closed diagram, independent of the parameter. -/
def readPin (R : Type) [CommRing R] : Term R (Pins R) Bool Empty .unit .unit :=
  (.put (pin R 3) : Term R (Pins R) Bool Empty .unit .wire).seq (probe false (pin R 0))

/-- The very same scalar observation returns the parameter, even for nilpotents. -/
theorem readPin_value {R : Type} [CommRing R] (t : R) :
    (pairedModel (forms t)).run (readPin R) 1 = t := by
  change (pairedModel (forms t)).run (probe false (pin R 0)) ((1 : R) • pin R 3) = t
  rw [one_smul, probe_apply]
  exact detector t

variable {k : Type} [Field k]

/-- Away from zero every proper ideal consists entirely of zero concrete maps. -/
theorem faithful (t : k) (ht : t ≠ 0) {L : Family (pairedModel (forms t))}
    (h : L.Proper) {a b} {f : Term k (Pins k) Bool Empty a b}
    (hf : L.has f) : (pairedModel (forms t)).run f = 0 := by
  let M := pairedModel (forms t)
  have e : Respects M M LinearMap.id := ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  exact e.maximal Function.surjective_id (fun z hz => (generic t ht z).mp (hz.1 false)) h hf

/-- At zero the largest proper ideal kills exactly the first y line on states. -/
theorem special_states (z : Pins k) :
    ((pairedModel (forms (0 : k))).invisible (symmetric 0)).has (.put z) ↔
      ∃ a : k, z = a • pin k 3 := by
  exact (Model.killed (M := pairedModel (forms (0 : k))) Function.surjective_id
    (symmetric _) (.put z)).symm.trans
      ((pairing_test (forms (0 : k)) (symmetric _) z).trans (special z))

/-- This ideal contains a genuinely nonzero concrete map. -/
theorem nontrivial (k : Type) [Field k] :
    ∃ L : Family (pairedModel (forms (0 : k))), L.Proper ∧ L.has (.put (pin k 3)) ∧
      (pairedModel (forms (0 : k))).run (.put (pin k 3)) ≠ 0 := by
  refine ⟨_,(Model.largest (M := pairedModel (forms (0 : k))) Function.surjective_id
    (symmetric _)).1,(special_states _).mpr ⟨1,(one_smul _ _).symm⟩,?_⟩
  intro e
  have h : (1 : k) • pin k 3 = 0 := LinearMap.congr_fun e 1
  rw [one_smul] at h
  have bad := congrFun h 3
  simp [pin] at bad

/-- Only the zero special state can be corrected to escape every scalar
context at first order. The proof supplies the generator and coordinate
hypotheses of the general lifting criterion. -/
theorem liftable (z : LinearMap.ker (Jet.combined (forms (0 : k)))) :
    (∃ u, Same (pairedModel (forms (DualNumber.eps : DualNumber k)))
      (.put (lift z u)) .zero) ↔ z = 0 := by
  have all (y : Pins (DualNumber k)) : ∃ w v, y = lift w v :=
    ⟨fun i => (y i).fst,fun i => (y i).snd,
      funext fun i => (TrivSqZeroExt.inl_fst_add_inr_snd_eq (y i)).symm⟩
  exact (Jet.contexts (forms (0 : k)) slope (forms DualNumber.eps)
    (symmetric _) lift all evaluate z).trans (persistent z)

end Incidence.Diagrams.Cubic
