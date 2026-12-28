module

public import CRT.Algebraic.Observation.Saturated

/-!
# A sharp two-prefix tradeoff

On the slice H = ε + 2 a signed pair makes both determinant
estimates tight, including a region outside the sufficient guard.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure
open Matrix

private def pair (a : ℂ) : Sq 2 := !![1,a; a+2,1]
private def gap (a : ℝ) := (1-a*(a+2))/2
private def signPair (t : ℂ) : Sq 2 := !![t,-t; -t,-t]
private def hub : Sq 2 := !![1,1; 1,-1]

private theorem fill (a : ℝ) : Fits hub (pair a) (signPair (gap a)) 1 := by
  let L : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ := of fun i j => Sum.elim (fun x => hub x j) (fun x => pair a j x) i
  let C : Sq 2 := !![((a : ℂ)+3)/2,(a+1)/2; (-1-a)/2,(a-1)/2]
  let R : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℂ := of fun i => Sum.elim ((1 : Sq 2) i) (C i)
  have b : block hub (pair a) (signPair (gap a)) = L * R := by
    apply Matrix.ext
    rintro (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;>
      simp [block,signPair,gap,L,R,C,hub,pair,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>
      ring
  refine ⟨Matrix.ext ?_,Matrix.ext ?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [b]
  exact (rank_mul_le_left _ _).trans (by simpa using L.rank_le_card_width)

/-- With a gap of two between reverse and forward limits, the normalized
prefix decision is sharp for every independent pair of positive caps. -/
theorem prefixPrice {ε δ P : ℝ} (a : 0 ≤ ε) (t : ε*(ε+2) ≤ 1) (d : 0 < δ) :
    (∃ M : Sq 2, Triangular.Control M ε (ε+2) ∧ Buys M 1 δ P) ↔
      1 ≤ ε*(ε+2) + 2*(δ*P) := by
  refine ⟨fun ⟨_,h,b⟩ => prefixLower h b,fun u => ⟨pair ε,?_,?_⟩⟩
  · constructor
    · intro i
      fin_cases i <;> rfl
    · intro i j h
      have r : i = 0 := by omega
      have s : j = 1 := by omega
      rw [r,s]
      exact (Complex.norm_real ε).le.trans (Real.norm_of_nonneg a).le
    · intro i j h
      have r : i = 1 := by omega
      have s : j = 0 := by omega
      rw [r,s]
      change ‖(ε : ℂ) + 2‖ ≤ ε + 2
      exact (norm_add_le (ε : ℂ) 2).trans (by simp [Real.norm_of_nonneg a])
  apply move (δ := 1) (P := gap ε) one_pos d (by unfold gap; linarith)
  refine ⟨_,_,fill ε,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hub]
  · have g : 0 ≤ gap ε := by unfold gap; linarith
    intro i j
    fin_cases i <;> fin_cases j <;> simp [signPair,Real.norm_of_nonneg g]

end Incidence.Pure
