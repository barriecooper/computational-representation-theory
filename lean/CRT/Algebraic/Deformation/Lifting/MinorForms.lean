module

public import CRT.Algebraic.Deformation.Lifting.LocalBudget
public import CRT.Algebraic.Deformation.Lifting.JointQuadraticResources

/-!
# Graded minor spaces of a tuple

Work in polynomial functions on complex coefficient space. Powers of the
coordinate span are homogeneous pieces. The index of `relations` is the
degree of the multiplier, so zero tests the cubics themselves.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Graded
open Matrix Module Submodule
open scoped Pointwise
variable {t n k : ℕ}

/-- Functions on coefficient vectors. -/
abbrev Forms (t : ℕ) := (Fin t → ℂ) → ℂ

/-- Coordinate linear form. -/
def X (i : Fin t) : Forms t := fun u => u i

/-- The degree-one space. -/
def L (t : ℕ) := span ℂ (Set.range (@X t))

/-- Each coordinate belongs to the linear system. -/
theorem coord (i : Fin t) : X i ∈ L t := subset_span (Set.mem_range_self i)

/-- There are finitely many coordinate words in each degree. -/
instance finite_piece (t k : ℕ) : FiniteDimensional ℂ ↥(L t ^ k) := by
  unfold L
  rw [span_pow]
  apply Module.Finite.span_of_finite
  induction k with
  | zero => simp
  | succ k h => rw [pow_succ]; exact h.mul (Set.finite_range _)

/-- An entry of the variable pencil. -/
def entry (T : Fin t → Sq n) (i j : Fin n) : Forms t :=
  ∑ a, T a i j • X a

/-- Entry evaluation uses the original mixed contraction. -/
theorem entry_apply (T : Fin t → Sq n) (i j : Fin n) (u : Fin t → ℂ) :
    entry T i j u = mixedContraction T u i j := by
  simp [entry,Finset.sum_apply,X,mixedContraction,mul_comm]

/-- The entry depends linearly on the coefficients. -/
theorem entry_mem (T : Fin t → Sq n) (i j : Fin n) : entry T i j ∈ L t :=
  sum_mem fun a _ => smul_mem _ _ (coord a)

/-- Ordered rows and columns, including harmless repetitions. -/
abbrev Pick (n : ℕ) := (Fin 3 → Fin n) × (Fin 3 → Fin n)

/-- An ordered cubic minor as a function. -/
def minor (T : Fin t → Sq n) (p : Pick n) : Forms t :=
  (Matrix.of fun i j => entry T (p.1 i) (p.2 j)).det

/-- Determinants commute with evaluation. -/
theorem minor_apply (T : Fin t → Sq n) (p : Pick n) (u : Fin t → ℂ) :
    minor T p u = ((mixedContraction T u).submatrix p.1 p.2).det := by
  simp [minor,det_fin_three,entry_apply]

/-- All cubics vanish at every rank-at-most-two direction. -/
theorem vanish {T : Fin t → Sq n} {u : Fin t → ℂ} (h : (mixedContraction T u).rank ≤ 2)
    (p : Pick n) : minor T p u = 0 := by
  rw [minor_apply]
  by_contra e
  have r := ((mixedContraction T u).rank_submatrix_le p.1 p.2).trans h
  rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr e))] at r
  norm_num at r

/-- Products of three linear forms are cubic. -/
theorem cubic {a b c : Forms t} (ha : a ∈ L t) (hb : b ∈ L t) (hc : c ∈ L t) :
    a*b*c ∈ L t ^ 3 := by
  rw [pow_succ,sq]
  exact mul_mem_mul (mul_mem_mul ha hb) hc

/-- Span of the ordered minors. -/
def cubics (T : Fin t → Sq n) := span ℂ (Set.range (minor T))

/-- Cubics multiplied by the full degree-k piece. -/
def relations (T : Fin t → Sq n) (k : ℕ) := cubics T * L t ^ k

/-- The homogeneous Hilbert function in degree k+3. -/
def H (T : Fin t → Sq n) (k : ℕ) :=
  finrank ℂ ↥(L t ^ (3+k)) - finrank ℂ (relations T k)

/-- Degree control for the rank test. -/
theorem contained (T : Fin t → Sq n) (k : ℕ) : relations T k ≤ L t ^ (3+k) := by
  rw [pow_add]
  refine Submodule.mul_le.mpr (fun a ha _ hb => mul_mem_mul (show a ∈ L t ^ 3 from ?_) hb)
  suffices h : cubics T ≤ L t ^ 3 from h ha
  apply span_le.mpr
  rintro _ ⟨p,rfl⟩
  simp only [minor,det_fin_three,of_apply]
  repeat' first | apply sub_mem | apply add_mem | apply cubic | apply entry_mem

/-- All minor products lie in one finite homogeneous piece. -/
instance finite_relations (T : Fin t → Sq n) (k : ℕ) :
    FiniteDimensional ℂ (relations T k) := Submodule.finiteDimensional_of_le (contained T k)

end Incidence.BilinearTensor.Graded
