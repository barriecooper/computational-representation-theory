module

public import CRT.Analytic.MEL.Degree
public import CRT.Analytic.MEL.PowerCircuits
public import CRT.Analytic.MEL.PowerLowerBounds

@[expose] public section

namespace Incidence

open Set Complex Polynomial
open scoped ENat

theorem mel_iterated_square_upper (n : ℕ) (U : Set ℂ) :
    melClass.Within U (fun z => z ^ (2 ^ n : ℕ)) n := by
  let a : Fin (n + 1) → ℂ → ℂ := fun v z => z ^ (2 ^ v.val : ℕ)
  apply MELCircuit.chain_within (fun _ => .mul) (fun _ => 1) a
  · exact fun _ => differentiableOn_id.pow _
  · intro z _
    simp [a]
  · intro i z _
    change z ^ (2 ^ (i.val + 1) : ℕ) = (1 * z ^ (2 ^ i.val : ℕ)) * (1 * z ^ (2 ^ i.val : ℕ))
    rw [pow_succ (2 : ℕ), pow_mul, pow_two, one_mul]
  · exact fun _ _ => rfl

theorem mel_iterated_square_global_lower (hB : PolynomialExponentialIndependence)
    {n b : ℕ} (hw : melClass.Within punctured (fun z => z ^ (2 ^ n : ℕ)) b) : n ≤ b := by
  obtain ⟨⟨V, D⟩, ⟨a⟩, hb⟩ := hw
  let p : Polynomial ℂ := X ^ (2 ^ n : ℕ)
  have a' : D.Assignment punctured (fun z => p.eval z) :=
    { a with readout := fun z hz => by simpa [p] using a.readout z hz }
  have hd := D.polynomial_degree_le_stored hB p a'
  have he : 2 ^ n ≤ 2 ^ D.dag.storedGateCount := by simpa [p] using hd
  exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he).trans hb

theorem mel_iterated_square_global_cost (hB : PolynomialExponentialIndependence) (n : ℕ) :
    melClass.intrinsic punctured (fun z => z ^ (2 ^ n : ℕ)) = n := by
  apply le_antisymm
  · exact (melClass.intrinsic_le_iff (n := n)).mpr (mel_iterated_square_upper n punctured)
  · cases n with
    | zero => exact bot_le
    | succ n =>
      apply Order.add_one_le_of_lt (x := (n : ℕ∞))
      apply lt_of_not_ge
      intro hw
      have h := mel_iterated_square_global_lower hB ((melClass.intrinsic_le_iff (n := n)).mp hw)
      omega

theorem mel_power_point_cost {m : ℕ} (hm : 2 < m) {x : ℂ} (hx : x ∈ punctured) :
    melClass.pointCost punctured (fun z => z ^ m) x = 2 := by
  apply le_antisymm
  · exact (melClass.pointCost_le_iff (n := 2)).mpr (mel_power_local_upper (by omega) hx)
  · apply Order.add_one_le_of_lt (x := (1 : ℕ∞))
    apply lt_of_not_ge
    rintro h
    obtain ⟨⟨U, ho, hxU, hU⟩, hw⟩ := (melClass.pointCost_le_iff (n := 1)).mp h
    exact mel_power_local_lower hm ho ⟨x, hxU⟩ hU hw

theorem mel_power_local_cost {m : ℕ} (hm : 2 < m) :
    melClass.localCost punctured (fun z => z ^ m) = 2 := by
  apply le_antisymm
  · exact iSup_le fun x => (mel_power_point_cost hm x.property).le
  · exact (mel_power_point_cost hm punctured_one).ge.trans
      (le_iSup (fun x : punctured => melClass.pointCost _ _ x.val) ⟨1, punctured_one⟩)

theorem mel_square_point_cost {x : ℂ} (hx : x ∈ punctured) :
    melClass.pointCost punctured (fun z => z ^ 2) x = 1 := by
  apply le_antisymm
  · exact (melClass.pointCost_le_iff (n := 1)).mpr
      ⟨⟨punctured, punctured_open, hx, Subset.rfl⟩, mel_iterated_square_upper 1 punctured⟩
  · apply Order.add_one_le_of_lt (x := (0 : ℕ∞))
    apply lt_of_not_ge
    intro h
    obtain ⟨⟨U, ho, hxU, _⟩, hw⟩ := (melClass.pointCost_le_iff (n := 0)).mp h
    exact mel_power_zero_budget_lower (by decide) ho ⟨x, hxU⟩ hw

theorem mel_square_local_and_global_cost :
    melClass.localCost punctured (fun z => z ^ 2) = 1 ∧
    melClass.intrinsic punctured (fun z => z ^ 2) = 1 := by
  have hl : melClass.localCost punctured (fun z => z ^ 2) = 1 := by
    apply le_antisymm
    · exact iSup_le fun x => (mel_square_point_cost x.property).le
    · exact (mel_square_point_cost punctured_one).ge.trans
        (le_iSup (fun x : punctured => melClass.pointCost _ _ x.val) ⟨1, punctured_one⟩)
  have hu := (melClass.intrinsic_le_iff (n := 1)).mpr (mel_iterated_square_upper 1 punctured)
  exact ⟨hl, le_antisymm hu (hl ▸ melClass.localCost_le_intrinsic punctured_open)⟩

theorem mel_iterated_square_connected_gap (hB : PolynomialExponentialIndependence) {n : ℕ}
    (hn : 2 ≤ n) :
    IsConnected punctured ∧ IsOpen punctured ∧
      melClass.localCost punctured (fun z => z ^ (2 ^ n : ℕ)) = 2 ∧
      melClass.intrinsic punctured (fun z => z ^ (2 ^ n : ℕ)) = n := by
  have hm : 2 < 2 ^ n := (show 2 < 2 ^ 2 by decide).trans_le
    (Nat.pow_le_pow_right (by decide) hn)
  exact ⟨puncturedPlane_connected, punctured_open, mel_power_local_cost hm,
    mel_iterated_square_global_cost hB n⟩

theorem mel_power16_connected_gap (hB : PolynomialExponentialIndependence) :
    IsConnected punctured ∧ IsOpen punctured ∧
      melClass.localCost punctured (fun z => z ^ 16) = 2 ∧
      melClass.intrinsic punctured (fun z => z ^ 16) = 4 :=
  mel_iterated_square_connected_gap hB (n := 4) (by decide)

#print axioms mel_iterated_square_global_cost
#print axioms mel_power_point_cost
#print axioms mel_iterated_square_connected_gap
#print axioms mel_square_local_and_global_cost
#print axioms mel_power16_connected_gap

end Incidence
