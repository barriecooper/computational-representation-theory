module

public import CRT.Algebraic.Observation.BitPurchase

/-!
# Necessity of two draws without a hard cap

A quantitative finite inequality passes to *any* convergent cutoffs.
It does not assume the policy implements a specified probability, or
require interchange of an infinite sum with a conditional expectation.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Parity.Paid
open Finset

open Fair
variable {d n : ℕ} {I : Type}

open Filter Topology
variable (a : Tilt)

/-- Fraction of tapes reaching any state question. -/
def chance (P : Plan I Quote d) : ℝ :=
  mean fun u => if active (tree P u) then 1 else 0

/-- Coin bill on actual mixed histories, including draws after access. -/
def draws (o : State n → I → Bool) (P : Plan I Quote d) :=
  Plan.bill (a.dist n) o P fun j => if j.isSome then 0 else 1

/-- Charge the current draw plus the mean of the two remaining bills. -/
theorem toss (o : State n → I → Bool) (l r : Plan I Quote d) :
    draws a o (.draw l r) = 1 + (draws a o l + draws a o r)/2 :=
  Plan.drawPrice _ _ _ _ _

/-- One fair branch splits the state-free decision to start. -/
theorem average (l r : Plan I Quote d) :
    chance (.draw l r) = (chance l + chance r)/2 := by
  unfold chance
  rw [fork]
  simp only [tree,pushBit,Fin.cons_zero,Fin.tail_cons,ite_true,Bool.false_eq_true,ite_false]

private theorem nonneg (o : State n → I → Bool) (P : Plan I Quote d) :
    0 ≤ draws a o P := by
  unfold draws Plan.bill Plan.sample mean
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro u _
  unfold Law.avg
  apply sum_nonneg
  intro s _
  apply mul_nonneg ((a.dist n).pos s).le
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  dsimp only
  split <;> norm_num

private theorem cheap (o : State n → I → Bool) (P : Plan I Quote d)
    (h : draws a o P < 1) : chance P = 0 ∨ chance P = 1 := by
  cases P with
  | stop => left; simp only [chance,tree,active,Bool.false_eq_true,ite_false,flat]
  | ask => right; simp only [chance,tree,active,ite_true,flat]
  | draw l r => rw [toss] at h; linarith [nonneg a o l, nonneg a o r]

/-- A finite tree with mean bill below two has some dyadic representation
of its start probability whose denominator also bounds the saving. -/
theorem denominator (o : State n → I → Bool) (P : Plan I Quote d)
    (h : draws a o P < 2) :
    ∃ k m : ℕ, 2^k * chance P = m ∧ 2^k * (2 - draws a o P) ≤ 2 := by
  induction P with
  | @stop d q =>
    refine ⟨0,0,by simp only [chance,tree,active,Bool.false_eq_true,ite_false,flat,
      mul_zero,Nat.cast_zero],?_⟩
    rw [pow_zero,one_mul]
    linarith [nonneg a o (.stop (d := d) q)]
  | ask i l r =>
    refine ⟨0,1,by simp only [chance,tree,active,ite_true,flat,pow_zero,one_mul,Nat.cast_one],?_⟩
    rw [pow_zero,one_mul]
    linarith [nonneg a o (.ask i l r)]
  | draw l r L R =>
    rw [toss] at h
    have b := nonneg a o l
    have c := nonneg a o r
    have step {x y u v : ℝ} (z : 0 ≤ y) (dy : v = 0 ∨ v = 1)
        (ih : ∃ k m : ℕ, 2^k * u = m ∧ 2^k * (2-x) ≤ 2) :
        ∃ k m : ℕ, 2^k * ((u+v)/2) = m ∧ 2^k * (2 - (1+(x+y)/2)) ≤ 2 := by
      obtain ⟨k,m,e,g⟩ := ih
      have pay : (2:ℝ)^(k+1) * (2 - (1+(x+y)/2)) ≤ 2 := by
        rw [pow_succ]
        linarith [mul_nonneg (show (0:ℝ) ≤ 2^k by positivity) z]
      rcases dy with t|t
      · exact ⟨k+1,m,by rw [t,pow_succ]; linarith,pay⟩
      · exact ⟨k+1,m+2^k,by rw [t,pow_succ]; push_cast; linarith,pay⟩
    rw [average,toss]
    by_cases e : draws a o r < 1
    · exact step c (cheap a o r e) (L (by linarith))
    · rw [add_comm (chance l),add_comm (draws a o l)]
      exact step b (cheap a o l (by linarith)) (R (by linarith))

/-- Distance from the required one-sixth probability controls any possible
saving. This bound counts every executed draw, regardless of its purpose. -/
theorem saving (o : State n → I → Bool) (P : Plan I Quote d) :
    2 ≤ draws a o P + 2 * |6 * chance P - 1| := by
  by_cases h : draws a o P < 2
  · obtain ⟨k,m,e,b⟩ := denominator a o P h
    have ne : 6*m ≠ 2^k := by
      intro z
      have bad : 3 ∣ 2^k := dvd_trans (by decide : 3 ∣ 6) ⟨m,z.symm⟩
      exact (by decide : ¬3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow bad)
    have p : (0:ℝ) < 2^k := by positivity
    have g : 1 ≤ (2:ℝ)^k * |6 * chance P - 1| := by
      rw [← abs_of_pos p,← abs_mul]
      rcases lt_or_gt_of_ne ne with u|u
      · have x : 6*(m:ℝ)+1 ≤ 2^k := by exact_mod_cast u
        exact le_trans (by linarith) (neg_le_abs _)
      · have x : (2:ℝ)^k + 1 ≤ 6*m := by exact_mod_cast u
        exact le_trans (by linarith) (le_abs_self _)
    apply (mul_le_mul_iff_right₀ p).mp
    linarith
  · linarith [abs_nonneg (6*chance P - 1)]

/-- Mean gain for a mixed controller under the original fine law. -/
def benefit (P : Plan (Option (Fin n)) Quote d) := reward a fine (tree P) / 2^d

/-- Mean executed reads, on the same law and independently padded tape. -/
def spend (P : Plan (Option (Fin n)) Quote d) := cost a fine (tree P) / 2^d

/-- Normalised constraints for six signs. -/
theorem squeeze (P : Plan (Option (Fin 6)) Quote d) :
    benefit a P ≤ chance P ∧ chance P ≤ spend a P - 5 * benefit a P := by
  obtain ⟨h,k,e⟩ := band a (n := 6) (by decide) (tree P)
  have eq : chance P = ((starts (tree P)).card : ℝ) / 2^d := by
    simp [chance,mean,starts]
  rw [eq,spend,benefit,← mul_div_assoc,← sub_div]
  norm_num at e
  exact ⟨div_le_div_of_nonneg_right (h.trans k) (by positivity),
    div_le_div_of_nonneg_right (by linarith) (by positivity)⟩

/-- No compatibility hypothesis is needed for this direction. Any sequence of
finite cutoffs converging to the target performance forces at least two mean
draws, even if the plans change with the cutoff. -/
theorem necessity (P : ∀ d, Plan (Option (Fin 6)) Quote d) {c b : ℝ}
    (goal : Tendsto (fun d => benefit a (P d)) atTop (𝓝 (1/6)))
    (reads : Tendsto (fun d => spend a (P d)) atTop (𝓝 c))
    (coins : Tendsto (fun d => draws a fine (P d)) atTop (𝓝 b))
    (budget : c ≤ 1) :
    c = 1 ∧ Tendsto (fun d => chance (P d)) atTop (𝓝 (1/6)) ∧ 2 ≤ b := by
  have top := reads.sub (goal.const_mul 5)
  have ge := le_of_tendsto_of_tendsto goal top (Eventually.of_forall fun d =>
    (squeeze a (P d)).1.trans (squeeze a (P d)).2)
  have e : c - 5 * (1/6) = 1/6 := by linarith
  rw [e] at top
  have p := tendsto_of_tendsto_of_tendsto_of_le_of_le goal top
    (fun d => (squeeze a (P d)).1) (fun d => (squeeze a (P d)).2)
  have m := coins.add (((p.const_mul 6).sub_const 1).abs.const_mul 2)
  have bound := ge_of_tendsto m (Eventually.of_forall fun d => saving a fine (P d))
  norm_num at bound
  exact ⟨by linarith,p,bound⟩

end Incidence.Transcript.Parity.Paid
