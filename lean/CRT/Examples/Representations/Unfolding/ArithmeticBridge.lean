module

public import CRT.Algebraic.Deformation.FourthTangent
public import CRT.Examples.Representations.Unfolding.FoldPrices

/-! # Comparing the marked gain policy with all affine coefficient slots -/

@[expose] public section

namespace Incidence.NestedSquare
open MvPolynomial ProductWitnessTangent MELMultivariateArithmetic MELMultivariateFiltration
open ProjectiveProductPrograms
noncomputable section

def splitResponse (u : Fin 2 → ℂ) : Fin 2 → Polynomials 1 :=
  ![u 0 • X 0 ^ 2,(2*u 1) • X 0 ^ 4]

theorem same_value (x : ℂ) (i : Fin 2) :
    eval (fun _ => x) (FourthPower.two.output i) = (point x (tower.output i)).1 := by
  rw [FourthPower.realized_two]
  fin_cases i <;> simp [FourthPower.target] <;> rfl

theorem same_change (x : ℂ) (u : Fin 2 → ℂ) (i : Fin 2) :
    eval (fun _ => x) (splitResponse u i) = responseAt x u i := by
  match i with
  | 0 =>
    rw [(values x u).1]
    simp [splitResponse,smul_eq_C_mul]
  | 1 =>
    rw [(values x u).2]
    simp [splitResponse,smul_eq_C_mul]
    ring

/-- The two implementations have the same marked input and output values.
Allowing readout slots absorbs even the independent inner-gain variations
without increasing the two-product budget. -/
theorem readout_absorbs (p : TupleProgram 1 2 (Fin 2)) (e : p.output = FourthPower.target)
    (u : Fin 2 → ℂ) : splitResponse u ∈ (J p).range := by
  apply readout_mem
  intro i
  have h : FourthPower.target i ∈ p.program.span :=
    (p.program.mem_span_iff _).mpr ⟨p.readout i,congrFun e i⟩
  match i with
  | 0 => exact p.program.span.smul_mem (u 0) h
  | 1 => exact p.program.span.smul_mem (2*u 1) h

theorem every_witness (p : TupleProgram 1 2 (Fin 2)) (e : p.output = FourthPower.target)
    (u : Fin 2 → ℂ) :
    ∃ d, ∀ x : ℂ, ∀ i, eval (fun _ => x) (J p d i) = responseAt x u i := by
  obtain ⟨d,hd⟩ := readout_absorbs p e u
  exact ⟨d,fun x i => by rw [hd,same_change]⟩

/-- In a fixed implementation, changing just the coefficient of the
first left input realizes the tied gain direction without moving readouts. -/
def gainSlot (a : ℂ) : Direction 1 2 (Fin 2) :=
  (Fin.lastCases (0,0) (stageDirection (a • inputForm 0 0) 0),0)

theorem gain_slot (a : ℂ) :
    J FourthPower.two (gainSlot a) = splitResponse (fun _ => a) := by
  let p : Program 1 1 := Program.empty.push (inputForm 0 0) (inputForm 0 0)
  have step : (gainSlot a).1.prefix = stageDirection (a • inputForm 0 0) 0 := by
    funext i
    fin_cases i
    rfl
  have last : (gainSlot a).1 (Fin.last 1) = (0,0) := rfl
  have scaled (c : ℂ) (f : AffineForm 1 0) (v : Fin 0 → Polynomials 1) :
      (c • f).eval v = c • f.eval v := by
    simp [AffineForm.eval,smul_smul,Pi.smul_apply]
  have early : registerDerivative p (gainSlot a).1.prefix 0 = a • X 0 ^ 2 := by
    unfold p
    rw [firstRegisterDerivative,step]
    simp [scaled,smul_eq_C_mul]
    ring
  funext i
  rw [J_apply]
  change formVariation _ (0 : AffineForm 1 2) _
    (registerDerivative (p.push (registerForm 0) (registerForm 0)) (gainSlot a).1) = _
  rw [registerDerivative_push,last]
  fin_cases i <;> simp [FourthPower.two,early,splitResponse,smul_eq_C_mul]
  simp [p,Program.registers]
  rw [map_ofNat]
  ring

end
end Incidence.NestedSquare

namespace Incidence.ProductWitnessTangent
open MvPolynomial

/-- The unit gain response of a multiplication is the very same sampled
request used by the redundant-product slot metric, for any separating batch.
Only the target is identified, not the parameter spaces. -/
theorem gain_slot_cost {a : ℂ} (ha : a ≠ 0) {n : ℕ} {Z : Fin n → Fin 1 → ℂ}
    (hz : Function.Injective (sample 2 Unit Z)) :
    IsLeast {q | ∃ d : SlotEnergy.Slots, batchJ (SlotEnergy.point a) Z d =
      (fun j _ => SquareForest.gains 1 (Z j 0) 1 (fun _ => 1) 0) ∧
        SlotEnergy.energy d = q} (‖a⁻¹‖^2) := by
  simpa only [SlotEnergy.target,map_pow,eval_X,SquareForest.gains_apply,one_mul] using
    SlotEnergy.batch_minimum ha hz

end Incidence.ProductWitnessTangent
