module

public import CRT.Algebraic.Deformation.Lifting.TenAction

/-!
# A primary action missing the minimum

The ordered determinants below preserve the column order of the original
calculation, including the non-increasing list for the mixed d term.
The first eight give the degree-ten certificate.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Ten
open Matrix Module Graded

/-- Ordered determinant for the d monomial. -/
theorem det_d :
    minor bad.slices (![0,1,2],![0,1,2]) = X 0 ^ 3 := by
  funext u
  rw [minor_apply,bad.evaluate,det_fin_three]
  norm_num [value,slot,X]; ring

/-- Ordered determinant for the x monomial. -/
theorem det_x :
    minor bad.slices (![0,3,4],![7,8,9]) = X 2 ^ 3 := by
  funext u
  rw [minor_apply,bad.evaluate,det_fin_three]
  norm_num [value,slot,X]; ring

/-- Ordered determinant for the y monomial. -/
theorem det_y :
    minor bad.slices (![1,2,4],![7,8,9]) = -(X 3 ^ 3) := by
  funext u
  rw [minor_apply,bad.evaluate,det_fin_three]
  norm_num [value,slot,X]; ring

/-- Ordered determinant for the z monomial. -/
theorem det_z :
    minor bad.slices (![2,3,4],![5,7,8]) = X 4 ^ 3 := by
  funext u
  rw [minor_apply,bad.evaluate,det_fin_three]
  norm_num [value,slot,X]; ring

/-- Ordered determinant for the aad monomial. -/
theorem det_aad :
    minor bad.slices (![0,1,2],![5,6,2]) = X 1 ^ 2 * X 0 := by
  funext u
  rw [minor_apply,bad.evaluate,det_fin_three]
  norm_num [value,slot,X]; ring_nf; simp

/-- Ordered determinant for the aax monomial. -/
theorem det_aax :
    minor bad.slices (![0,1,3],![5,6,9]) = -(X 1 ^ 2 * X 2) := by
  funext u
  rw [minor_apply,bad.evaluate,det_fin_three]
  norm_num [value,slot,X]; ring_nf; simp

/-- Ordered determinant for the aay monomial. -/
theorem det_aay :
    minor bad.slices (![0,1,2],![5,6,9]) = X 1 ^ 2 * X 3 := by
  funext u
  rw [minor_apply,bad.evaluate,det_fin_three]
  norm_num [value,slot,X]; ring_nf; simp

/-- Ordered determinant for the aaz monomial. -/
theorem det_aaz :
    minor bad.slices (![0,1,2],![5,6,8]) = -(X 1 ^ 2 * X 4) := by
  funext u
  rw [minor_apply,bad.evaluate,det_fin_three]
  norm_num [value,slot,X]; ring_nf; simp

/-- Ordered determinant for the add monomial. -/
theorem det_add :
    minor bad.slices (![0,1,2],![0,6,2]) = X 1 * X 0 ^ 2 := by
  funext u
  rw [minor_apply,bad.evaluate,det_fin_three]
  norm_num [value,slot,X]; ring

private theorem member {f : Graded.Forms 5} {p : Pick 10} (h : minor bad.slices p = f) :
    f ∈ cubics bad.slices := Submodule.subset_span ⟨p,h⟩

private theorem negative {f : Graded.Forms 5} {p : Pick 10} (h : minor bad.slices p = -f) :
    f ∈ cubics bad.slices := (Submodule.neg_mem_iff _).mp (member h)

/-- Exactly one surviving dimension in all degrees from ten onwards. -/
theorem hilbert (k : ℕ) (h : 7 ≤ k) : H bad.slices k = 1 := by
  apply le_antisymm
  · apply axis 1 (by omega)
    · intro i ne
      fin_cases i
      · exact member det_d
      · exact (ne rfl).elim
      · exact member det_x
      · exact negative det_y
      · exact member det_z
    · intro i ne
      fin_cases i
      · exact member det_aad
      · exact (ne rfl).elim
      · exact negative det_aax
      · exact member det_aay
      · exact negative det_aaz
  · apply points (fun _ : Fin 1 => Pi.single 1 1) _ (fun _ => thin)
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    simpa using congrFun hc 1

/-- Even varying all five slices cannot achieve the minimum. -/
theorem excluded : bad.slices ∉ closure (programs 10 5 5) := by
  intro h
  have b := border (bad.independent faithful) h 7
  rw [hilbert 7 le_rfl] at b
  omega

/-- Six is a lower bound only. -/
theorem lower {r : ℕ} (h : bad.slices ∈ closure (programs 10 5 r)) : 6 ≤ r := by
  have a := regular_budget_lower (t := 5) bad.slices (Pi.single 0 1)
    (by rw [bad.normalized]; simp) h
  by_contra! e
  have : r = 5 := by omega
  subst r
  exact excluded h

end Incidence.BilinearTensor.Ten
