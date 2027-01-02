module

public import CRT.Algebraic.Observation.StoppedInnovation

/-!
# Spending a fractional query cap

Weight a history by its probability times its query price. Rank by
expected benefit per unit price. `allocate` constructs an ideal optimum
even with a partially funded tie. `certificate` works with other ways
of splitting the same tie and with slack when the shadow price is zero.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Law
open Finset
open scoped Classical

variable {S T U : Type} [Fintype S]

/-- An ideal continuation probability, with no representation charge yet. -/
def Rate (a : S → ℝ) := ∀ s, 0 ≤ a s ∧ a s ≤ 1

/-- Buy every strictly better cell, skip every worse one. -/
def Ranked (v a : S → ℝ) (t : ℝ) :=
  ∀ s, (t < v s → a s = 1) ∧ (v s < t → a s = 0)

/-- The threshold certificate applies against any fractional competitor,
even when it uses extra information to split a tie. -/
theorem certificate {w v a b : S → ℝ} {t : ℝ}
    (pos : ∀ s, 0 ≤ w s) (rule : Ranked v a t) (legal : Rate b)
    (cap : t * (∑ s, w s * b s) ≤ t * (∑ s, w s * a s)) :
    ∑ s, w s * b s * v s ≤ ∑ s, w s * a s * v s := by
  have h : ∑ s, (w s * b s * v s - t * (w s * b s)) ≤
      ∑ s, (w s * a s * v s - t * (w s * a s)) := by
    apply sum_le_sum
    intro s _
    have e : b s * (v s - t) ≤ a s * (v s - t) := by
      rcases lt_trichotomy (v s) t with f|f|f
      · rw [(rule s).2 f,zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (legal s).1 (by linarith)
      · simp [f]
      · rw [(rule s).1 f]
        exact mul_le_mul_of_nonneg_right (legal s).2 (by linarith)
    linarith only [mul_le_mul_of_nonneg_left e (pos s)]
  simp only [sum_sub_distrib,← mul_sum] at h
  linarith

/-- Equal randomisation on ties keeps the rule observable from the score. -/
def splitTie (t p z : ℝ) : ℝ := if t < z then 1 else if z < t then 0 else p

private theorem bracket [Nonempty S] (w v : S → ℝ) (B : ℝ)
    (lo : 0 ≤ B) (hi : B ≤ ∑ s, w s) :
    ∃ i, (∑ s with v i < v s, w s) ≤ B ∧ B ≤ ∑ s with v i ≤ v s, w s := by
  obtain ⟨j,_,top⟩ := exists_max_image univ v univ_nonempty
  let good := univ.filter fun i => (∑ s with v i < v s, w s) ≤ B
  have hj : j ∈ good := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have e : (univ.filter fun s => v j < v s) = ∅ := by
      ext s
      simp [not_lt.mpr (top s (mem_univ _))]
    rwa [e,sum_empty]
  obtain ⟨i,h,least⟩ := exists_min_image good v ⟨j,hj⟩
  refine ⟨i,(mem_filter.mp h).2,?_⟩
  by_cases ne : (univ.filter fun s => v s < v i).Nonempty
  · obtain ⟨k,hk,maxi⟩ := exists_max_image _ v ne
    have small := (mem_filter.mp hk).2
    have eq : (univ.filter fun s => v i ≤ v s) = univ.filter fun s => v k < v s := by
      ext s
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨small.trans_le,fun z => le_of_not_gt fun y =>
        z.not_ge (maxi s (mem_filter.mpr ⟨mem_univ _,y⟩))⟩
    rw [eq]
    exact le_of_not_gt fun a => small.not_ge (least k (mem_filter.mpr ⟨mem_univ _,a.le⟩))
  · have all (s : S) : v i ≤ v s := le_of_not_gt fun z =>
      ne ⟨s,mem_filter.mpr ⟨mem_univ _,z⟩⟩
    simpa [all] using hi

/-- Every cap from zero to full funding has an attained fractional
optimum. Here w is probability times price and v is benefit per price. -/
theorem allocate [Nonempty S] (w v : S → ℝ) (B : ℝ) (pos : ∀ s, 0 < w s)
    (nn : ∀ s, 0 ≤ v s) (lo : 0 ≤ B) (hi : B ≤ ∑ s, w s) :
    ∃ t p, let a := fun s => splitTie t p (v s)
           0 ≤ t ∧ 0 ≤ p ∧ p ≤ 1 ∧ Rate a ∧ Ranked v a t ∧
           (∑ s, w s * a s) = B ∧
           ∀ b, Rate b → (∑ s, w s * b s) ≤ B →
             ∑ s, w s * b s * v s ≤ ∑ s, w s * a s * v s := by
  obtain ⟨i,l,h⟩ := bracket w v B lo hi
  let t := v i
  let A := ∑ s with t < v s, w s
  let D := ∑ s with v s = t, w s
  have d : 0 < D := sum_pos (fun s _ => pos s) ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have eq : (∑ s with t ≤ v s, w s) = A + D := by
    unfold A D
    rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    rcases lt_trichotomy (v s) t with z|z|z
    · simp [z.not_ge,z.ne,not_lt.mpr z.le]
    · simp [z]
    · simp [z,z.le,z.ne']
  change B ≤ ∑ s with t ≤ v s, w s at h
  rw [eq] at h
  change A ≤ B at l
  let p := (B-A)/D
  have lb : 0 ≤ p := div_nonneg (by linarith) d.le
  have ub : p ≤ 1 := (div_le_iff₀ d).mpr (by linarith)
  let a := fun s => splitTie t p (v s)
  have spent : ∑ s, w s * a s = B := by
    have e : (∑ s, w s * a s) = A + D*p := by
      unfold A D
      rw [sum_filter,sum_filter,sum_mul,← sum_add_distrib]
      apply sum_congr rfl
      intro s _
      rcases lt_trichotomy (v s) t with z|z|z
      · simp [a,splitTie,z,z.ne,not_lt.mpr z.le]
      · simp [a,splitTie,z]
      · simp [a,splitTie,z,z.ne']
    rw [e,show D*p = B-A from mul_div_cancel₀ _ d.ne']
    ring
  have rank : Ranked v a t := by
    intro s
    exact ⟨fun z => by simp [a,splitTie,z],fun z => by simp [a,splitTie,z,not_lt.mpr z.le]⟩
  refine ⟨t,p,nn i,lb,ub,?_,rank,spent,fun b hb cost => ?_⟩
  · intro s
    simp only [splitTie]
    split_ifs <;> constructor <;> linarith
  · exact certificate (fun s => (pos s).le) rank hb
      (mul_le_mul_of_nonneg_left (cost.trans spent.ge) (nn i))

end Incidence.Transcript.Law
