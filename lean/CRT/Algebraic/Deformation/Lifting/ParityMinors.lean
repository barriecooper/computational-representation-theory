module

public import CRT.Algebraic.Deformation.Lifting.ParityAction
public import CRT.Algebraic.Deformation.Lifting.MinorCover

/-!
# Vandermonde minors in the square-zero family

Three moment rows give every distinct triple of column forms up to a
nonzero scalar. The two check equations then supply all data cubes.
Two pivot rows give the required mixed monomials directly.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Parity.Checks
open Matrix Module Graded
variable {t : ℕ} (b : Checks t) (h : 5 ≤ t)
include h

/-- Three distinct columns contribute a nonzero Vandermonde factor. -/
theorem triple (i j l : Fin t) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
    b.F i * b.F j * b.F l ∈ cubics b.action.slices := by
  let p : Pick (t+t) :=
    (![left (row h 0),left (row h 1),left (row h 2)],![right i,right j,right l])
  let c := (w j - w i) * (w l - w i) * (w l - w j)
  have ne : c ≠ 0 := mul_ne_zero (mul_ne_zero (distinct ij.symm) (distinct il.symm))
    (distinct jl.symm)
  have e : minor b.action.slices p = c • (b.F i * b.F j * b.F l) := by
    funext u
    rw [minor_apply,RadicalAction.evaluate,det_fin_three]
    simp [p,moment_row,c]
    ring
  have m : c • (b.F i * b.F j * b.F l) ∈ cubics b.action.slices :=
    Submodule.subset_span ⟨p,e⟩
  simpa [inv_smul_smul₀ ne] using (cubics b.action.slices).smul_mem c⁻¹ m

private theorem row_ne : row h 0 ≠ b.o ∧ row h 0 ≠ b.a := by
  constructor <;> intro e <;> have := congrArg Fin.val e <;>
    norm_num [row,b.ho,b.ha] at this

/-- Scalar and data cubes. -/
theorem cube (i : Fin t) (ne : i ≠ b.a) : X i ^ 3 ∈ cubics b.action.slices := by
  by_cases e : i = b.o
  · subst i
    let r := ![left b.o,left b.a,left (row h 0)]
    apply Submodule.subset_span
    refine ⟨(r,r),?_⟩
    funext u
    rw [minor_apply,RadicalAction.evaluate,det_fin_three]
    obtain ⟨x,y⟩ := b.row_ne h
    simp [r,diag,b.ne,b.ne.symm,x,y,x.symm,y.symm,X]
    ring
  · have eq : b.F i = X i := funext fun u => b.data u e ne
    rw [← eq]
    exact cubes _ b.F b.sum b.moment (b.triple h) i

/-- The two pivot rows detect every transverse variable at the exceptional axis. -/
theorem mixed (i : Fin t) (ne : i ≠ b.a) :
    X b.a ^ 2 * X i ∈ cubics b.action.slices := by
  let r := ![left b.o,left b.a,left (row h 0)]
  apply Submodule.subset_span
  obtain ⟨x,y⟩ := b.row_ne h
  by_cases e : i = b.o
  · subst i
    refine ⟨(r,![right b.o,right b.a,left (row h 0)]),?_⟩
    funext u
    rw [minor_apply,RadicalAction.evaluate,det_fin_three]
    simp [r,diag,off,b.ne,b.ne.symm,x.symm,y.symm,X]
    ring_nf; simp
  · refine ⟨(r,![right b.o,right b.a,right i]),?_⟩
    funext u
    rw [minor_apply,RadicalAction.evaluate,det_fin_three]
    have z : (row h 0).val - 2 = 0 := rfl
    simp [r,off,b.ne,b.ne.symm,Ne.symm e,ne.symm,x,y,z,b.data _ e ne,X]
    ring_nf; simp

/-- In every size at least ten the graded obstruction rules out the minimum. -/
theorem small (k : ℕ) (big : 2*t ≤ 3+k) : H b.action.slices k ≤ 1 :=
  axis b.a big (b.cube h) (b.mixed h)

end Incidence.BilinearTensor.Parity.Checks
