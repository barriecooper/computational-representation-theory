module

public import CRT.Algebraic.Deformation.FinalProduct
public import CRT.Examples.Representations.Unfolding.SquareForest

/-! # Joint coefficient limits and finite tests for marked output jets -/

@[expose] public section

namespace Incidence.ProductWitnessTangent
open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
noncomputable section
namespace FourthPower

abbrev Coords := Fin 2 → ℕ → ℂ

def coords (p : Fin 2 → Polynomials 1) : Coords :=
  fun j k => (p j).coeff (Finsupp.single 0 k)

def jets (t : ℕ) : Set (Coords × Coords) :=
  {z | ∃ p : TupleProgram 1 t (Fin 2), ∃ d, z = (coords p.output,coords (J p d))}

def condition (z : Coords × Coords) :=
  z.2 0 3 * z.1 1 4 + z.1 0 3 * z.2 1 4 = z.2 0 4 * z.1 1 3 + z.1 0 4 * z.2 1 3

theorem fails : ¬ condition (coords target,coords request) := by
  have diff (a b : ℕ) (ne : a ≠ b) :
      Finsupp.single (0 : Fin 1) a ≠ Finsupp.single 0 b :=
    fun eq => ne (by simpa using DFunLike.congr_fun eq 0)
  simp [condition,coords,target,request,coeff_X_pow,diff 2 3 (by decide),
    diff 4 3 (by decide),diff 2 4 (by decide),diff 3 4 (by decide)]

theorem excludes_two : (coords target,coords request) ∉ closure (jets 2) := by
  have closed : IsClosed {z | condition z} := by
    unfold condition
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have sub : jets 2 ⊆ {z | condition z} := by
    rintro z ⟨p,d,rfl⟩
    exact tangent_minor _ _ (high_power (n := 1) (0 : Fin 1) 3 (by decide))
      (high_power 0 4 (by decide)) p d 0 1
  exact fun h => fails (closure_minimal sub closed h)

theorem border_minimum : IsLeast {t | (coords target,coords request) ∈ closure (jets t)} 3 := by
  refine ⟨subset_closure (show (coords target,coords request) ∈ jets 3 from
    ⟨three,changeReadout,by rw [realized_three.1,realized_three.2]⟩),?_⟩
  intro t h
  by_contra! lt
  by_cases e : t = 2
  · subst t; exact excludes_two h
  have bound : 2^t < 4 := by
    obtain rfl|rfl : t = 0 ∨ t = 1 := by omega
    all_goals decide
  have closed : IsClosed {z : Coords × Coords | z.1 1 4 = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have sub : jets t ⊆ {z : Coords × Coords | z.1 1 4 = 0} := by
    rintro z ⟨p,d,rfl⟩
    exact high_power (0 : Fin 1) 4 bound _ (p.program.output_degree_le (p.readout 1))
  have bad : coords target 1 4 = 0 := closure_minimal sub closed h
  simp [coords,target,coeff_X_pow] at bad

end FourthPower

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

def pairTarget : boundedOutputs 2 4 (Fin 2) :=
  ⟨![X 1 ^ 2,X 1 ^ 4],by intro i; fin_cases i <;> simp [totalDegree_X_pow]⟩

theorem pair_realized : ∃ p : TupleProgram 2 2 (Fin 2), p.output = pairTarget.val := by
  refine ⟨⟨(Program.empty.push (inputForm 0 1) (inputForm 0 1)).push (registerForm 0)
    (registerForm 0),![registerForm 1,registerForm 0]⟩,?_⟩
  funext i
  fin_cases i <;> simp [pairTarget,TupleProgram.output,Program.output,Program.registers] <;> ring

def cubicTarget : boundedOutputs 2 4 (Fin 2) :=
  ⟨![X 1 ^ 3,0],by intro i; fin_cases i <;> simp [totalDegree_X_pow]⟩

/-- One and the same batch exhibits a witness-dependent repair and a
uniform obstruction, on different output fibres. The extra input is free. -/
theorem contrasting_batch :
    ∃ Z : Fin 25 → Fin 2 → ℂ,
      Function.Injective (sample 4 (Fin 2) Z) ∧
      sample 4 _ Z (realized (binaryWitness false)) =
        sample 4 _ Z (realized (binaryWitness true)) ∧
      (∀ m, sample 4 _ Z markedTarget ∈ (batchJ (binaryWitness m) Z).range ↔ m = true) ∧
      (∀ p : TupleProgram 2 2 (Fin 2), sample 4 _ Z (realized p) = sample 4 _ Z pairTarget →
        sample 4 _ Z cubicTarget ∉ (batchJ p Z).range) := by
  obtain ⟨Z,hz,eq,_,h⟩ := common_batch
  refine ⟨Z,hz,eq,fun m => (h m).2.2.2,?_⟩
  rintro p hp ⟨d,hd⟩
  have out : p.output = pairTarget.val := congrArg Subtype.val (hz hp)
  have dir : J p d = cubicTarget.val :=
    congrArg Subtype.val (hz (show sample 4 _ Z (boundedJ p d) = _ from hd))
  have e := tangent_minor _ _ (high_power (n := 1) (1 : Fin 2) 3 (by decide))
    (high_power 1 4 (by decide)) p d 0 1
  rw [out,dir] at e
  have diff (a b : ℕ) (ne : a ≠ b) :
      Finsupp.single (1 : Fin 2) a ≠ Finsupp.single 1 b :=
    fun eq => ne (by simpa using DFunLike.congr_fun eq 1)
  simp [cubicTarget,pairTarget,coeff_X_pow,diff 2 3 (by decide),
    diff 4 3 (by decide),diff 2 4 (by decide),diff 3 4 (by decide)] at e

end
end Incidence.ProductWitnessTangent
