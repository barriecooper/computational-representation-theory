module

public import CRT.Algebraic.Affine.CycleHarmonic

@[expose] public section

namespace Incidence.AffineGraph.Cycle

noncomputable section

def refinedLength (m : ℕ) : Edges (0+m) ℝ := fun _ => 1 / (m+1)

theorem refinedLength_pos (m : ℕ) (i : Fin (0+m) ⊕ Unit) :
    0 < refinedLength m i := by
  unfold refinedLength
  positivity

theorem refinedLength_total (m : ℕ) : total (0+m) (refinedLength m) = 1 := by
  unfold refinedLength
  rw [total_constant, nsmul_eq_mul, Nat.zero_add, Nat.cast_add, Nat.cast_one]
  field_simp

theorem balanced_harmonic (m : ℕ) (z : Edges 0 ℝ) :
    balanced₁ m z = harmonic (refinedLength m) (total 0 z) := by
  funext i
  rw [harmonic, refinedLength_total, div_one, total_zero]
  change z (.inr ()) / (↑m+1) = z (.inr ()) * (1 / (↑m+1))
  rw [mul_one_div]

theorem coarse_edgePair (z f : Edges 0 ℝ) :
    edgePair (fun _ => 1) z f = total 0 z * total 0 f := by
  simp [edgePair, pairing, Fintype.sum_sum_type, total_zero]

/-- Path summation is the adjoint of balanced refinement at unit total length. -/
theorem balanced_adjoint (m : ℕ) (filled : Bool) (z : Edges 0 ℝ) (e : Edges (0+m) ℝ) :
    edgePair (refinedLength m) (balanced₁ m z) e =
      edgePair (fun _ => 1) z ((collapseMany (R := ℝ) 0 filled m).f₁ e) := by
  rw [balanced_harmonic, edgePair_harmonic _ (refinedLength_pos m),
    refinedLength_total, div_one, coarse_edgePair, collapseMany_total]

theorem balanced_isometry (m : ℕ) (filled : Bool) (z : Edges 0 ℝ) :
    edgeEnergy (refinedLength m) (balanced₁ m z) = edgeEnergy (fun _ => 1) z := by
  unfold edgeEnergy
  rw [balanced_adjoint m filled, balanced_retraction]

theorem collapse_pythagoras (m : ℕ) (filled : Bool) (e : Edges (0+m) ℝ) :
    edgeEnergy (refinedLength m) e =
      edgeEnergy (fun _ => 1) ((collapseMany (R := ℝ) 0 filled m).f₁ e) +
      edgeEnergy (refinedLength m) (e - balanced₁ m ((collapseMany (R := ℝ) 0 filled m).f₁ e)) := by
  rw [energy_decomposition _ e (refinedLength_pos m)]
  simp only [edgeEnergy, coarse_edgePair, balanced_harmonic, collapseMany_total, refinedLength_total, div_one, pow_two]

theorem collapse_nonexpansive (m : ℕ) (filled : Bool) (e : Edges (0+m) ℝ) :
    edgeEnergy (fun _ => 1) ((collapseMany (R := ℝ) 0 filled m).f₁ e) ≤
      edgeEnergy (refinedLength m) e := by
  rw [collapse_pythagoras m filled]
  exact le_add_of_nonneg_right (pairing_nonneg _ _ fun i =>
    inv_nonneg.mpr (refinedLength_pos m i).le)

end

end Incidence.AffineGraph.Cycle
