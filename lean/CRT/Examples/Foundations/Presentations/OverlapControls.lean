module

public import CRT.Examples.Foundations.Presentations.OverlapGraph
public import CRT.Algebraic.Affine.CycleSubdivision
public import CRT.Examples.Complexity.PrecisionAtlases

@[expose] public section

namespace Incidence.AffineGraph.Cycle

open Set Linearized CRT.Escape

theorem triangle_class_nonzero :
    let C := overlap (R := ℝ) 2 false
    let z : C.Z1 := ⟨fun _ => 1, LinearMap.mem_ker.mpr rfl⟩
    (LinearMap.range C.boundary).mkQ z ≠ 0 := by
  intro C z h
  have hz : z ∈ LinearMap.range C.boundary :=
    (Submodule.Quotient.mk_eq_zero _).mp h
  obtain ⟨u, hu⟩ := hz
  have he : (graph 2).deltaOver u = fun _ => 1 := congrArg Subtype.val hu
  have hc := total_delta 2 u
  rw [he, total_constant] at hc
  norm_num at hc

theorem normalized_residual (n : ℕ) :
    let e : Edges n ℝ := fun _ => 1 / (n + 1)
    total n e = 1 ∧ ‖mean e‖ = 1 / (n + 1) := by
  intro e
  have hp : 0 < (n + 1 : ℝ) := by positivity
  have he : total n e = 1 := by
    change total n (fun _ => (1 : ℝ) / (n + 1)) = 1
    rw [total_constant, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  exact ⟨he, by rw [mean, he, Real.norm_of_nonneg (by positivity)]⟩

def accumulationBudget (k : ℕ) : Set ℕ :=
  {n | ‖total n (fun _ => (1 : ℝ))‖ ≤ (k + 1 : ℝ)}

theorem accumulation_escape :
    filtrationLocus (fun n : ℕ => (n : OnePoint ℕ)) accumulationBudget =
      {OnePoint.infty} := by
  have he (k : ℕ) : (accumulationBudget k)ᶜ = tail id k := by
    ext n
    change ¬ ‖total n (fun _ => (1 : ℝ))‖ ≤ (k + 1 : ℝ) ↔ k < n
    rw [total_constant, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one,
      Real.norm_of_nonneg (by positivity), add_le_add_iff_right]
    exact not_congr (by exact_mod_cast (Iff.rfl : n ≤ k ↔ n ≤ k)) |>.trans not_le
  simpa only [filtrationLocus, he, locus, closedTail] using Examples.nat_onePoint_escape

end Incidence.AffineGraph.Cycle

namespace Incidence.AtlasDispatch.Dyadic

/-- The joint readout cancels a shared perturbation in the actual input
to both affine evaluators. Each branch separately keeps the perturbation. -/
theorem fork_joint_readout (q q' : ℚ) :
    (affineChart true).eval q - (affineChart false).eval q = 1 / 8 ∧
    (affineChart true).eval q - (affineChart true).eval q' = 2 * (q - q') ∧
    (affineChart false).eval q - (affineChart false).eval q' = 2 * (q - q') := by
  simp only [affineChart, ite_true, Bool.false_eq_true, ite_false]
  constructor
  · ring
  · constructor <;> ring

end Incidence.AtlasDispatch.Dyadic
