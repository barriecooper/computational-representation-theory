module

public import CRT.Representations.Diagrams.Cubic
public import CRT.Representations.Diagrams.Jet

/-!
# A first-order detector in the cubic family

The binary specialization is a fibre of a ring-valued formula. Evaluate it
over the dual numbers to compare arbitrary moving pins. The obstruction
test identifies exactly which special states admit invisible lifts.
-/

@[expose] public section
noncomputable section
namespace Incidence.Diagrams.Cubic

open TrivSqZeroExt
variable {k : Type} [Field k]

/-- Put a state and its correction on the six dual-number pins. -/
def lift (z u : Pins k) : Pins (DualNumber k) := fun i => inl (z i) + inr (u i)

/-- A stationary coordinate state is the same pin over the larger ring. -/
theorem lift_pin (k : Type) [Field k] (j : Fin 6) :
    lift (pin k j) 0 = pin (DualNumber k) j := by
  funext i
  by_cases h : j = i <;> simp [lift, pin, h]

/-- Evaluation with the actual nilpotent parameter agrees with the two
coefficients of the combined linear test, including motion of both inputs. -/
theorem evaluate (i : Bool) (z u w v : Pins k) :
    forms DualNumber.eps i (lift z u) (lift w v) =
      Jet.pairing (forms (0 : k)) slope i z u w v := by
  cases i <;> apply TrivSqZeroExt.ext <;>
    simp [forms, slope, cross, smul_eq_mul, Jet.pairing, lift,
      -TrivSqZeroExt.snd_mul, DualNumber.snd_mul] <;> abel

/-- Testing against arbitrary dual-number states is exactly the combined jet test. -/
theorem allProbes (z u : Pins k) :
    Jet.Invisible (Jet.combined (forms (0 : k))) (Jet.combined (slope (k := k))) z u ↔
    ∀ i w, forms DualNumber.eps i (lift z u) w = 0 := by
  rw [Jet.paired]
  constructor
  · intro h i w
    have e : lift (fun j => (w j).fst) (fun j => (w j).snd) = w :=
      funext fun j => inl_fst_add_inr_snd_eq (w j)
    rw [← e, evaluate]
    exact h i _ _
  · intro h i w v
    rw [← evaluate]
    exact h i _

/-- The detector always returns the same first-order coefficient on the
special line. Neither an input correction nor probe motion can cancel it. -/
theorem coefficient (a : k) (u v : Pins k) :
    forms DualNumber.eps false (lift (a • pin k 3) u) (lift (pin k 0) v) = inr a := by
  have h := (special (a • pin k 3)).mpr ⟨a,rfl⟩
  rw [evaluate, Jet.pairing, h, h, nullProbe]
  simp [slope, cross, pin, smul_eq_mul]

/-- Every correction to the first y pin is detected by the first x pin. -/
theorem obstruction (u v : Pins k) :
    forms DualNumber.eps false (lift (pin k 3) u) (lift (pin k 0) v) ≠ 0 := by
  have h := coefficient 1 u v
  rw [one_smul] at h
  intro e
  have bad : (1 : k) = 0 := by
    simpa only [snd_inr, snd_zero] using congrArg TrivSqZeroExt.snd (h.symm.trans e)
  exact one_ne_zero bad

/-- On the common special kernel, the obstruction class vanishes only at zero. -/
theorem persistent (z : LinearMap.ker (Jet.combined (forms (0 : k)))) :
    Jet.obstruction (Jet.combined (forms (0 : k))) (Jet.combined (slope (k := k))) z = 0 ↔ z = 0 := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (Jet.lift_iff _ (Jet.combined slope) z).mpr h
    obtain ⟨a, ha⟩ := (special (z : Pins k)).mp
      (fun i w => LinearMap.congr_fun (congrFun hu.1 i) w)
    have test := (allProbes z u).mp hu false (lift (pin k 0) 0)
    rw [ha, coefficient] at test
    have az : a = 0 := congrArg TrivSqZeroExt.snd test
    apply Subtype.ext
    rw [ha, az, zero_smul]
    rfl
  · intro hz
    rw [hz, map_zero]

end Incidence.Diagrams.Cubic
