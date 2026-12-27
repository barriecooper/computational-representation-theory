module

public import CRT.Algebraic.Affine.RestrictedMatching
public import CRT.Examples.Foundations.Presentations.OverlapGraph

/-!
# Parallel marks with incompatible lifts
Re-export the original cycle examples as well as the general matching interface.
-/

@[expose] public section

namespace Incidence.AffineGraph

/-- Parallel edges are independent marks on separate overlap inputs,
while the same endpoint potentials must serve both. -/
theorem parallel_marks_no_match :
    (fun e : Bool => if e then (1 : ℝ) else 0) ∉
      LinearMap.range (parallelGraph.deltaOver (R := ℝ)) := by
  rintro ⟨u, hu⟩
  have h₀ : u true - u false = 0 := congrFun hu false
  have h₁ : u true - u false = 1 := congrFun hu true
  linarith

end Incidence.AffineGraph
