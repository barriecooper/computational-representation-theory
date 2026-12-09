module

public import CRT.Analytic.MEL.PuncturedClassification
public import CRT.Analytic.MEL.PowerLowerBounds
public import CRT.Analytic.MEL.Results.PowerEightUpper
public import CRT.Representations.Sections.PolynomialLocalGlobal

@[expose] public section

namespace Incidence
open Set Complex Polynomial
open scoped ENat Topology

theorem mel_power8_global_lower : ¬ melClass.Within punctured (fun x => x ^ 8) 2 := by
  rintro ⟨⟨V, D⟩, ⟨a⟩, hc⟩
  have hb : D.layer D.output ≤ 2 := (D.layer_le_stored _).trans hc
  obtain hz | ⟨k, g, hk, hg, hg0, he⟩ :=
    D.second_layer_form a D.output_reachable hb
  · have h := a.readout 1 punctured_one
    rw [hz punctured_one] at h
    simp at h
  · let s : ℂ := D.outputScale
    have hs : s ≠ 0 := Units.ne_zero _
    have hh : EqOn (fun x => s * g x) (fun x => x ^ (8 - k)) punctured := by
      intro x hx
      have h := a.readout x hx
      change s * a.value D.output x = x ^ 8 at h
      rw [he hx] at h
      apply mul_left_cancel₀ (pow_ne_zero k (show x ≠ 0 from hx))
      calc
        x ^ k * (s * g x) = s * (x ^ k * g x) := by ring
        _ = x ^ 8 := h
        _ = _ := by rw [← pow_add, show k + (8 - k) = 8 by omega]
    have hclosed := isClosed_eq ((continuous_const (y := s)).mul hg) (continuous_id.pow (8 - k))
    have h0 := closure_minimal hh hclosed ((dense_compl_singleton (0 : ℂ)) 0)
    exact (mul_ne_zero hs hg0) (h0.trans (zero_pow (by omega)))


theorem mel_power8_global_cost : melClass.intrinsic punctured (fun x => x ^ 8) = 3 := by
  apply le_antisymm
  · exact (melClass.intrinsic_le_iff (n := 3)).mpr (mel_power8_global_upper punctured)
  · have h := lt_of_not_ge fun h => mel_power8_global_lower
      ((melClass.intrinsic_le_iff (n := 2)).mp h)
    exact Order.add_one_le_of_lt h


theorem mel_power8_local_lower {U : Set ℂ} (ho : IsOpen U) (hn : U.Nonempty) (hU : U ⊆ punctured) :
    ¬ melClass.Within U (fun x => x ^ 8) 1 :=
  mel_power_local_lower (by decide) ho hn hU

theorem mel_power8_point_cost {x : ℂ} (hx : x ∈ punctured) :
    melClass.pointCost punctured (fun z => z ^ 8) x = 2 := by
  apply le_antisymm
  · exact (melClass.pointCost_le_iff (n := 2)).mpr (mel_power8_local_upper hx)
  · apply Order.add_one_le_of_lt (x := (1 : ℕ∞))
    apply lt_of_not_ge
    rintro h
    obtain ⟨⟨U, ho, hxU, hU⟩, hw⟩ := (melClass.pointCost_le_iff (n := 1)).mp h
    exact mel_power8_local_lower ho ⟨x, hxU⟩ hU hw

theorem mel_power8_local_cost : melClass.localCost punctured (fun x => x ^ 8) = 2 := by
  rw [WitnessClass.localCost]
  apply le_antisymm
  · exact iSup_le fun x => (mel_power8_point_cost x.property).le
  · exact (mel_power8_point_cost punctured_one).ge.trans (le_iSup (fun x : punctured => melClass.pointCost punctured (fun z => z ^ 8) x.val)
        ⟨1, punctured_one⟩)

theorem mel_power8_connected_gap :
    IsConnected punctured ∧ IsOpen punctured ∧
    melClass.localCost punctured (fun x => x ^ 8) = 2 ∧
    melClass.intrinsic punctured (fun x => x ^ 8) = 3 :=
  ⟨puncturedPlane_connected, punctured_open, mel_power8_local_cost, mel_power8_global_cost⟩

theorem polynomial_power8_comparison :
    polynomialClass.localCost punctured (fun x => x ^ 8) = 3 ∧
    polynomialClass.intrinsic punctured (fun x => x ^ 8) = 3 := by
  have hw : polynomialClass.Within punctured (fun x => x ^ 8) 3 := by
    refine ⟨⟨Fin 4, PolynomialCircuit.squaring 3⟩, ?_, (PolynomialCircuit.stored_squaring 3).le⟩
    intro x _
    change (PolynomialCircuit.squaring 3).polynomial.eval x = x ^ 8
    simp [PolynomialCircuit.polynomial_squaring]
  have hu := (polynomialClass.intrinsic_le_iff (n := 3)).mpr hw
  have he : polynomialClass.intrinsic punctured (fun x => x ^ 8) = 3 := by
    apply le_antisymm hu
    apply Order.add_one_le_of_lt (x := (2 : ℕ∞))
    apply lt_of_not_ge
    intro h
    have hw' := (polynomialClass.intrinsic_le_iff (n := 2)).mp h
    have hl : 3 ≤ 2 := power_budget_lower (n := 3) punctured_open
      ⟨1, punctured_one⟩ (fun _ _ => rfl) hw'
    omega
  exact ⟨(polynomial_no_finite_gap punctured_open ⟨1, punctured_one⟩ (by simp [he])).trans he, he⟩

#print axioms mel_power8_connected_gap

end Incidence
