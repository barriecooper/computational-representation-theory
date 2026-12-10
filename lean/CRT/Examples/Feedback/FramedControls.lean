module

public import CRT.Algebraic.Feedback.Framed
public import CRT.Algebraic.Feedback.Resolvent

@[expose] public section

namespace Incidence.FeedbackControls

open Matrix AffineFeedback

abbrev keepFirst : Matrix (Fin 2) (Fin 2) ℤ := diagonal ![0, 1]
abbrev forcing : Fin 2 → ℤ := ![4, 0]

theorem singular_inconsistent : ¬ Nonempty (Fibre (residual keepFirst) ![4, 1]) := by
  rintro ⟨⟨z, hz⟩⟩
  have impossible := congrFun hz 1
  norm_num [AffineFeedback.residual, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.one_apply, Matrix.diagonal_apply] at impossible

def solution₀ : Fibre (residual keepFirst) forcing :=
  ⟨![4, 0], funext fun i => by
    fin_cases i <;> decide⟩

def solution₁ : Fibre (residual keepFirst) forcing :=
  ⟨![4, 1], funext fun i => by
    fin_cases i <;> decide⟩

theorem singular_same_first : ∀ z : Fibre (residual keepFirst) forcing, z.val 0 = 4 := by
  intro z
  have h := congrFun z.property 0
  simpa [AffineFeedback.residual, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.one_apply, Matrix.diagonal_apply] using h

theorem singular_second_separates : solution₀.val 1 ≠ solution₁.val 1 := by decide

abbrev flipInt : Matrix (Fin 1) (Fin 1) ℤ := of fun _ _ => -1

theorem unique_periodic_equilibrium :
    ∀ z : Fibre (residual flipInt) 0, z.val = 0 := by
  intro z
  funext i
  have h := congrFun z.property i
  fin_cases i
  norm_num [AffineFeedback.residual, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.one_apply] at h ⊢
  omega

theorem periodic_zero_forcing :
    (residual flipInt) 0 = 0 ∧
      state flipInt (fun _ => 0) (fun _ => 1) 1 0 = -1 ∧
      state flipInt (fun _ => 0) (fun _ => 1) 2 0 = 1 :=
  ⟨map_zero _, by decide, by decide⟩

/-- Both off-diagonal edges, and both loops, have nonzero weight. The two
length-two contributions to every entry cancel. -/
abbrev cancelling : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; -1, -1]

theorem cancelling_is_cyclic :
    cancelling 0 1 ≠ 0 ∧ cancelling 1 0 ≠ 0 := by decide

theorem cancelling_square : cancelling ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- A cyclic complex control. On the first vertex the two-step loop
has weight i², while the return through the other vertex has weight 1. -/
abbrev phaseCancellation : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I, 1; 1, -Complex.I]

theorem phaseCancellation_pair :
    phaseCancellation 0 0 * phaseCancellation 0 0 = -1 ∧
    phaseCancellation 0 1 * phaseCancellation 1 0 = 1 ∧
    pathWeight phaseCancellation 2 0 0 = 0 := by
  refine ⟨Complex.I_mul_I, one_mul _, ?_⟩
  rw [pathWeight_eq_pow, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  change Complex.I * Complex.I + 1 * 1 = 0
  rw [Complex.I_mul_I, one_mul, neg_add_cancel]

end Incidence.FeedbackControls
