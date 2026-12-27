module

public import CRT.Algebraic.Deformation.Lifting.CircleMarket

/-!
# A strict unequal-radius improvement
With two products at height one the common-circle floor binds. Preserving
node distance while moving the centre reduces the active constant error.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open Matrix Polynomial
open scoped ComplexConjugate
open ProductWitnessTangent ProjectiveProductPrograms

/-- Rational nodes of separation one, with unequal moduli. -/
def asymmetric : Fin 2 → ℂ := ![3/5,-(2/5)]

private theorem invPair :
    (nodeMatrix asymmetric)⁻¹ = (!![2/5,3/5;1,-1] : Matrix (Fin 2) (Fin 2) ℂ) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num [nodeMatrix,asymmetric,Matrix.one_apply]

/-- The two exact row prices are 1/4 and 11/50. -/
theorem unequalPrices (k : Fin 2) :
    price asymmetric 1 (fun _ => 1/100) k = if k = 0 then 1/4 else 11/50 := by
  unfold price boxCost
  rw [invPair,Fin.sum_univ_two]
  change (∑ i : Fin 1, _) + _ = _
  rw [Fin.sum_univ_one,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases k <;> norm_num [high,asymmetric,norm_div]

/-- The asymmetric program fits the same height and its exact information
threshold is a quarter. -/
theorem unequalDecision (L : ℝ) :
    slotHeight (placed asymmetric 1).program ≤ 1 ∧
    (Possible asymmetric 1 (Box (1/100)) L ↔ 1/4 ≤ L) := by
  have i : Function.Injective asymmetric := by
    intro j k
    fin_cases j <;> fin_cases k <;> norm_num [asymmetric]
  constructor
  · apply (nodeSlots le_rfl (z := asymmetric) (by
      intro j;fin_cases j <;> norm_num [asymmetric,norm_div])).mpr
    rw [invPair]
    intro k j
    fin_cases k <;> fin_cases j <;> norm_num [norm_div]
  rw [show Box (n := 2) (1/100) = Caps (fun _ => 1/100) from rfl,
    nodeBox le_rfl zero_le_one (fun _ => by norm_num) i]
  simp_rw [unequalPrices]
  constructor
  · intro h
    simpa using h 0
  intro h k
  split <;> linarith

/-- Even adaptive policies with feasible common-circle zero paths pay at least 0.26. -/
theorem circlePenalty {L : ℝ} {P : Policy 2 ℂ} {F} (a : Listed 1 (zeroPath P))
    (h : adaptiveRisk P 1 (Box (1/100)) F L) : 13/50 ≤ L := by
  obtain ⟨r,hr,hu,s,t⟩ :=
    (market le_rfl le_rfl zero_le_one (by norm_num) (box_noise 2 (1/100))).mp ⟨P,F,a,h⟩
  have c := (slots le_rfl le_rfl hr hu).mp s
  have d := le_of_max_le_left ((minimax le_rfl hr hu (by norm_num) zero_le_one
    (box_noise 2 (1/100))).mp t)
  norm_num at c d
  nlinarith

end Incidence.BilinearTensor.Noisy
