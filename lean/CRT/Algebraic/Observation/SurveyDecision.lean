module

public import CRT.Algebraic.Observation.Leakage

/-!
# A common-grid budget decision

Five phases and twelve directions distinguish one product from two.
-/

@[expose] public section
namespace Incidence.Triangular
open ProjectiveProductPrograms

/-- At error one quarter and leakage one sixteenth, two products work
and every smaller budget fails on exactly the same sixty readings. -/
theorem decision :
    (∃ p : TupleProgram 6 2 Unit, Survey 3 5 p (1/16) (1/4)) ∧
    ∀ k < 2, ¬∃ p : TupleProgram 6 k Unit, Survey 3 5 p (1/16) (1/4) := by
  constructor
  · apply (measured (n := 3) (k := 2) (N := 5) (η := 1/16) (τ := 1/4) (by decide) (by decide) (by norm_num)).mpr
    let M : Matrix (Fin 3) (Fin 3) ℂ := !![1,0,-1/4; 4,1,0; 0,1,1]
    let L : Matrix (Fin 3) (Fin 2) ℂ := !![1,0; 0,1; -4,1]
    let R : Matrix (Fin 2) (Fin 3) ℂ := !![1,0,-1/4; 4,1,0]
    have e : M = L * R := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [M,L,R,Matrix.mul_apply,Fin.sum_univ_two]
    refine ⟨M,?_,?_,?_,?_⟩
    · rw [e]
      exact (Matrix.rank_mul_le_right _ _).trans (by simpa using R.rank_le_card_height)
    · intro i
      fin_cases i <;> simp [M]
    · intro i j h
      fin_cases i <;> fin_cases j <;> norm_num [M,norm_div] at *
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [M,norm_div] at *
  intro k hk h
  have a : 2^k < 5 := by interval_cases k <;> decide
  obtain ⟨M,r,c⟩ := (measured (n := 3) (η := 1/16) (τ := 1/4) (by decide) a (by norm_num)).mp h
  have := corner c (r.trans (show k ≤ 1 by omega)) (by decide) (by norm_num)
  norm_num at this

end Incidence.Triangular
