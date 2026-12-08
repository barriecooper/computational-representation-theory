module

public import CRT.Analytic.MEL.Results.AnnulusControl
public import CRT.Analytic.MEL.Results.ThreeGateRigidity

@[expose] public section

namespace Incidence.MELAnnulusControl

open Set Complex Polynomial
open scoped ENat BigOperators

theorem shiftedPower_no_reachable_mul {m : ℕ} (hm : m ≠ 0) :
    Nat.card {v // (shiftedPowerCircuit hm).IsReachableMul v} = 0 := by
  have h : IsEmpty {v // (shiftedPowerCircuit hm).IsReachableMul v} := by
    constructor
    rintro ⟨v, _, k, hk⟩
    fin_cases v
    · change (OperandNode.input () : OperandNode Unit ℂ MELGate) = .gate .mul k at hk
      cases hk
    · change (OperandNode.gate .exp 1 : OperandNode Unit ℂ MELGate) = .gate .mul k at hk
      cases hk
    · change (OperandNode.gate .log 1 : OperandNode Unit ℂ MELGate) = .gate .mul k at hk
      cases hk
    · change (OperandNode.gate .log 1 : OperandNode Unit ℂ MELGate) = .gate .mul k at hk
      cases hk
    · change (OperandNode.gate .exp 1 : OperandNode Unit ℂ MELGate) = .gate .mul k at hk
      cases hk
  exact Nat.card_eq_zero.mpr (Or.inl h)

theorem shiftedPower_degree (m : ℕ) : (shiftedPolynomial ^ m).natDegree = m := by
  rw [natDegree_pow]
  simp [shiftedPolynomial]

theorem shiftedPower_within_four {m : ℕ} (hm : m ≠ 0) :
    melClass.Within annulus (fun z => (z - shift) ^ m) 4 := by
  let a := shiftedPowerAssignment hm
  have b : (shiftedPowerCircuit hm).Assignment annulus (fun z => (z - shift) ^ m) :=
    { a with readout := fun z hz => by simpa [shiftedPolynomial] using a.readout z hz }
  exact ⟨⟨_, shiftedPowerCircuit hm⟩, ⟨b⟩, (shiftedPowerCircuit_cost hm).le⟩

theorem shiftedPower_annulus_cost (hB : PolynomialExponentialIndependence) {m : ℕ} (hm : 8 < m) :
    melClass.intrinsic annulus (fun z => (z - shift) ^ m) = 4 := by
  apply le_antisymm
  · exact (melClass.intrinsic_le_iff (n := 4)).mpr (shiftedPower_within_four (by omega))
  · apply Order.add_one_le_of_lt (x := (3 : ℕ∞))
    apply lt_of_not_ge
    intro h
    obtain ⟨⟨V, D⟩, ⟨a⟩, hb⟩ := (melClass.intrinsic_le_iff (n := 3)).mp h
    have a' : D.Assignment annulus (fun z => (shiftedPolynomial ^ m).eval z) :=
      { a with readout := fun z hz => by simpa [shiftedPolynomial] using a.readout z hz }
    have hd := D.polynomial_degree_le_eight_of_stored_le_three hB _ a' annulus_open
      annulus_connected annulus_subset_punctured annulus_no_coordinate_log hb
    rw [shiftedPower_degree] at hd
    omega

theorem shiftedPower_global_degree (hB : PolynomialExponentialIndependence) {V : Type}
    [Fintype V] (D : MELCircuit V) (m : ℕ) (a : D.Assignment punctured (fun z => (z - shift) ^ m)) :
    m ≤ 2 ^ Nat.card {v // D.IsReachableMul v} ∧ m ≤ 2 ^ D.dag.storedGateCount := by
  have a' : D.Assignment punctured (fun z => (shiftedPolynomial ^ m).eval z) :=
    { a with readout := fun z hz => by simpa [shiftedPolynomial] using a.readout z hz }
  have h := D.polynomial_degree_bound hB _ a'
  rw [shiftedPower_degree] at h
  exact ⟨h, h.trans (Nat.pow_le_pow_right (by decide) D.reachableMul_le_stored)⟩

theorem shiftedIteratedSquare_global_lower (hB : PolynomialExponentialIndependence) (n : ℕ) :
    (n : ℕ∞) ≤ melClass.intrinsic punctured (fun z => (z - shift) ^ (2 ^ n : ℕ)) := by
  refine le_iInf ?_
  rintro ⟨⟨V, D⟩, ⟨a⟩⟩
  have h := (shiftedPower_global_degree hB D _ a).2
  exact_mod_cast (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

/-- Translate by a compatible logarithm of exp, then use shared squarings. -/
theorem shiftedIteratedSquare_global_upper (n : ℕ) :
    melClass.Within punctured (fun z => (z - shift) ^ (2 ^ n : ℕ)) (n + 2) := by
  let ops : Fin (n + 2) → MELGate := Fin.cons .exp (Fin.cons .log (fun _ => .mul))
  let a : Fin (n + 3) → ℂ → ℂ :=
    Fin.cons id (Fin.cons exp (fun i z => (z - shift) ^ (2 ^ i.val : ℕ)))
  apply MELCircuit.chain_within ops (fun _ => 1) a
  · intro v
    refine Fin.cases differentiableOn_id (Fin.cases differentiable_exp.differentiableOn (fun i => ?_)) v
    exact (differentiableOn_id.sub (differentiableOn_const _)).pow _
  · exact fun _ _ => rfl
  · intro i z _
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) i
    · change exp z = exp (1 * z)
      rw [one_mul]
    · change exp ((z - shift) ^ (2 ^ (0 : ℕ) : ℕ)) = 1 * exp z
      rw [pow_zero, pow_one, one_mul, exp_sub, show exp shift = 1 from exp_two_pi_mul_I, div_one]
    · change (z - shift) ^ (2 ^ (j.val + 1) : ℕ) =
        (1 * (z - shift) ^ (2 ^ j.val : ℕ)) * (1 * (z - shift) ^ (2 ^ j.val : ℕ))
      rw [pow_succ (2 : ℕ), pow_mul, pow_two, one_mul]
  · exact fun _ _ => rfl

theorem shiftedIteratedSquare_global_cost_bounds (hB : PolynomialExponentialIndependence)
    (n : ℕ) :
    (n : ℕ∞) ≤ melClass.intrinsic punctured (fun z => (z - shift) ^ (2 ^ n : ℕ)) ∧
      melClass.intrinsic punctured (fun z => (z - shift) ^ (2 ^ n : ℕ)) ≤ ((n + 2 : ℕ) : ℕ∞) :=
  ⟨shiftedIteratedSquare_global_lower hB n,
    (melClass.intrinsic_le_iff (n := n + 2)).mpr (shiftedIteratedSquare_global_upper n)⟩

theorem shiftedPower_cost_ge_four_of_superset (hB : PolynomialExponentialIndependence)
    {m : ℕ} (hm : 8 < m) {U : Set ℂ} (hU : annulus ⊆ U) :
    (4 : ℕ∞) ≤ melClass.intrinsic U (fun z => (z - shift) ^ m) := by
  rw [← shiftedPower_annulus_cost hB hm]
  exact melClass.intrinsic_restrict hU

theorem shiftedIteratedSquare_gap (hB : PolynomialExponentialIndependence) (B : ℕ) :
    ∃ n : ℕ, melClass.intrinsic annulus (fun z => (z - shift) ^ (2 ^ n : ℕ)) = 4 ∧
      (4 : ℕ∞) + B ≤ melClass.intrinsic punctured (fun z => (z - shift) ^ (2 ^ n : ℕ)) := by
  let n := max 5 (4 + B)
  have hn : 5 ≤ n := le_max_left _ _
  have hm : 8 < 2 ^ n := (by decide : 8 < 2 ^ 5).trans_le (Nat.pow_le_pow_right (by decide) hn)
  refine ⟨n, shiftedPower_annulus_cost hB hm, ?_⟩
  have hB' : (4 : ℕ∞) + B ≤ (n : ℕ∞) := by exact_mod_cast (le_max_right 5 (4 + B))
  exact hB'.trans (shiftedIteratedSquare_global_lower hB n)

theorem shiftedPower_no_zero_product_program {m : ℕ} (hm : 1 < m) :
    ¬ ∃ p : MELArithmetic.Program 0, ∃ f : MELArithmetic.AffineForm 0,
      p.output f = shiftedPolynomial ^ m := by
  rintro ⟨p, f, h⟩
  cases p
  have he : MELArithmetic.Program.empty.output f = C (f 0) + C (f 1) * X := by
    simp [MELArithmetic.Program.output, MELArithmetic.AffineForm.eval, Fin.sum_univ_succ,
      MELArithmetic.basis, Polynomial.smul_eq_C_mul]
  rw [he] at h
  have hd := natDegree_add_le (C (f 0)) (C (f 1) * X)
  rw [h, shiftedPower_degree, natDegree_C] at hd
  have hb := natDegree_C_mul_X_pow_le (f 1) 1
  rw [pow_one] at hb
  omega

/-- This actual annulus witness cannot yield an arithmetic program within its
reachable multiplication count when the readout is nonlinear. -/
theorem shiftedPower_extraction_obstruction {m : ℕ} (hm : 1 < m) :
    ¬ ∃ n ≤ Nat.card {v // (shiftedPowerCircuit (m := m) (by omega)).IsReachableMul v},
      ∃ p : MELArithmetic.Program n, ∃ f : MELArithmetic.AffineForm n,
        p.output f = shiftedPolynomial ^ m := by
  rintro ⟨n, hn, p, f, he⟩
  rw [shiftedPower_no_reachable_mul] at hn
  obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
  exact shiftedPower_no_zero_product_program hm ⟨p, f, he⟩

#print axioms shiftedPower_extraction_obstruction
#print axioms shiftedIteratedSquare_gap

end Incidence.MELAnnulusControl
