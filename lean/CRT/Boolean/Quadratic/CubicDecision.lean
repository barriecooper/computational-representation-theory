module

public import CRT.Boolean.Quadratic.FourGateBound
public import CRT.Boolean.Quadratic.TripleDecision

/-! # Exact unrestricted cost of two cubic columns

Apply the four-gate bound to arbitrary ordered stores. Transfer through
the exact count equivalence without changing pins or duplicating gates.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs.Triples
variable {j k : ℕ}

/-- A second family bound, sharp at two columns. For j ≥ 3 the cubic
bound already gives at least as much. -/
theorem extra (wide : 2 ≤ j) (t : Computes false (outputs j) k) : 3*j+3 ≤ k := by
  obtain ⟨a,b,_⟩ := construction j
  obtain ⟨u,v,w⟩ := prices j
  have n : Module.finrank F (Input j) = 6*j := by simp [Input]
  have := fourGateBound (s := 3*j-2) a b (by omega) (by omega)
    (by omega) (by omega) (by omega) t
  omega

/-- Exact minimum for arbitrary ordered histories, including arbitrary
cross-column products and cancellations. -/
theorem twoColumns : IsLeast {k | Computes false (outputs 2) k} 9 := by
  obtain ⟨S,p,m⟩ := (construction 2).2.2
  exact ⟨⟨S,forget_parallel p,m⟩,fun _ h => extra le_rfl h⟩

/-- Nine shared ANDs on the twelve original pins are necessary and
sufficient in ordinary XOR–AND syntax. -/
theorem circuitTwo : IsLeast {k | XAG.Realizes false (outputs 2) k} 9 :=
  ⟨XAG.exact_iff.mpr twoColumns.1,fun _ h => twoColumns.2 (XAG.exact_iff.mp h)⟩

end Incidence.BooleanQuadratic.Pairs.Triples
