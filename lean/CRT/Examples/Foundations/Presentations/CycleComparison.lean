module

public import CRT.Algebraic.Affine.BalancedSubdivision
public import CRT.Algebraic.Affine.CycleMatching
public import CRT.Examples.Foundations.Presentations.OverlapControls

@[expose] public section

namespace Incidence.AffineGraph.Cycle

open Linearized Set CRT.Escape

theorem restricted_triangle_nonzero :
    let G := graph 2
    let T := G.restricted (R := ℝ)
    T.connecting (T.localTargets.rangeRestrict (G.lift (0, fun _ => 1))) ≠ 0 := by
  intro G T h
  have ht := graph_connecting_total (n := 2) (fun _ => 1) 0
  have hz : T.connecting (T.localTargets.rangeRestrict (G.lift (0, fun _ => 1))) = 0 := h
  change classTotal 2 (G.classEquiv (T.connecting
    (T.localTargets.rangeRestrict (G.lift (0, fun _ => 1))))) = total 2 (fun _ => 1) at ht
  rw [hz, map_zero, map_zero, total_constant] at ht
  norm_num at ht

theorem normalized_class_and_bounds (n : ℕ) :
    let l : Edges n ℝ := fun _ => 1 / (n + 1)
    let C := (graph n).incidence (R := ℝ)
    let z : C.Z1 := ⟨l, LinearMap.mem_ker.mpr rfl⟩
    classTotal n ((LinearMap.range C.boundary).mkQ z) = 1 ∧
      repairInf l l = 1 ∧ ‖mean l‖ = 1 / (n + 1) := by
  intro l C z
  have hh := normalized_residual n
  have ht : total n l = 1 := hh.1
  refine ⟨(classTotal_mk n l).trans ht, ?_, hh.2⟩
  rw [repairInf_eq l l (fun _ => by positivity), ht, norm_one, div_one]

/-- The least integer bound of the closing coordinate for unit fine
data is the number of pieces; compare this with normalized transport. -/
def collapseBudget (k : ℕ) : Set ℕ :=
  {m | Uniform ((collapseMany (R := ℝ) 0 false m).f₁ (fun _ => 1)) (k+1 : ℝ)}

theorem collapseBudget_iff (m k : ℕ) : m ∈ collapseBudget k ↔ m ≤ k := by
  constructor
  · intro h
    have he := h (.inr ())
    rw [(collapseMany_unit 0 m false).2, Real.norm_of_nonneg (by positivity), add_le_add_iff_right] at he
    exact_mod_cast he
  · intro h i
    have hu : Uniform ((collapseMany (R := ℝ) 0 false m).f₁ (fun _ => 1)) ((m+1 : ℝ)*1) :=
      collapseMany_sup 0 m false _ (fun _ => by simp)
    have hh : (m : ℝ) ≤ k := by exact_mod_cast h
    exact (hu i).trans (by linarith)

theorem collapse_escape :
    filtrationLocus (fun m : ℕ => (m : OnePoint ℕ)) collapseBudget = {OnePoint.infty} := by
  have h (k : ℕ) : (collapseBudget k)ᶜ = tail id k := by
    ext m
    exact (not_congr (collapseBudget_iff m k)).trans not_le
  simpa only [filtrationLocus, h, locus, closedTail] using Examples.nat_onePoint_escape

/-- An executable rational interface solve, using the same path
integration as the sharp real residual proof. -/
def solveRational (n : ℕ) (r : Edges n ℚ) : Vertices n ℚ × ℚ :=
  let μ := total n r / (n+1)
  (potential n (r - fun _ => μ), μ)

theorem solveRational_residual (n : ℕ) (r : Edges n ℚ) :
    r - (graph n).deltaOver (solveRational n r).1 = fun _ => (solveRational n r).2 := by
  let c : Edges n ℚ := fun _ => total n r / (n+1)
  have hc : total n c = total n r := by
    change total n (fun _ => total n r / (n+1)) = _
    rw [total_constant, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  have h : total n (r-c) = 0 := by rw [map_sub, hc, sub_self]
  change r - (graph n).deltaOver (potential n (r-c)) = c
  rw [potential_exact n (r-c) h]
  abel

theorem rational_control :
    let s := solveRational 2 (spike (3 : ℚ))
    s.1 0 = 0 ∧ s.1 1 = -1 ∧ s.1 2 = -2 ∧ s.2 = 1 := by decide +kernel

end Incidence.AffineGraph.Cycle
