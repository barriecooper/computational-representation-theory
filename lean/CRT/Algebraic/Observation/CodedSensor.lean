module

public import CRT.Algebraic.Observation.ExpectedReads

/-! # Quantizing a supplied noisy sign

The sensor has one address. Its posterior changes with the law but
the output codes do not. Nearest-code projection gives three possible
gains and one read suffices to implement the best of them.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Parity.Tilt
open Finset
variable (a : Tilt) {n : ℕ} {mode : Policy}

/-- Gains of zero, a half-sign, and a full sign, respectively. -/
def gain := max 0 (max (a.rho - 1/4) (2*a.rho - 1))

/-- Quantization error for every legal code, even one chosen adaptively. -/
theorem rounding (b : Bool) (q : Quote) :
    a.rho^2 - a.gain ≤ (a.rho * sign b - q.value)^2 := by
  have z : 0 ≤ a.gain := le_max_left _ _
  have h : a.rho - 1/4 ≤ a.gain := le_trans (le_max_left _ _) (le_max_right _ _)
  have f : 2*a.rho - 1 ≤ a.gain := le_trans (le_max_right _ _) (le_max_right _ _)
  cases q with
  | zero => cases b <;> norm_num [sign,Quote.value] <;> linarith
  | full c => cases c <;> cases b <;> norm_num [sign,Quote.value] <;> linarith [a.range_rho.1]
  | half c => cases c <;> cases b <;> norm_num [sign,Quote.value] <;> linarith [a.range_rho.1]

/-- One pair of legal leaf labels attains the bound for either answer. -/
theorem nearest : ∃ code : Bool → Quote, ∀ b,
    (a.rho * sign b - (code b).value)^2 = a.rho^2 - a.gain := by
  unfold gain
  rcases max_choice (0:ℝ) (max (a.rho - 1/4) (2*a.rho - 1)) with e|e <;> rw [e]
  · exact ⟨fun _ => .zero,fun b => by cases b <;> norm_num [Quote.value,sign]⟩
  rcases max_choice (a.rho - 1/4) (2*a.rho - 1) with h|h <;> rw [h]
  · exact ⟨Quote.half,fun b => by cases b <;> norm_num [Quote.value,sign] <;> ring⟩
  · exact ⟨Quote.full,fun b => by cases b <;> norm_num [Quote.value,sign] <;> ring⟩

private theorem splitLoss (hn : 0 < n) (t : Tree Unit) :
    loss a (@sensor n) t = 1 - a.rho^2 + (a.dist n).risk a.estimate (t.run ∘ sensor) := by
  have e : Determines (@coarse n) (t.run ∘ sensor) :=
    fun _ _ h => congrArg t.run (funext fun _ => h)
  unfold loss
  rw [(a.projection hn).split e,a.residual hn]

private theorem leafCode (t : Tree Unit) (x : Unit → Bool) :
    ∃ q : Quote, t.run x = q.value := by
  induction t with
  | leaf q => exact ⟨q,rfl⟩
  | ask i l r hl hr => rw [Tree.run]; split <;> assumption

private theorem lower (hn : 0 < n) (t : Tree Unit) :
    1 - a.gain ≤ loss a (@sensor n) t := by
  rw [a.splitLoss hn]
  have b : a.rho^2 - a.gain ≤ (a.dist n).risk a.estimate (t.run ∘ sensor) := by
    calc
      _ = ∑ s, (a.dist n).mass s * (a.rho^2 - a.gain) := by
        rw [← sum_mul,(a.dist n).total,one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro s _
        apply mul_le_mul_of_nonneg_left _ ((a.dist n).pos s).le
        obtain ⟨q,h⟩ := leafCode t (sensor s)
        rw [Function.comp_apply,h]
        exact a.rounding (coarse s) q
  linarith

private theorem readOnce (hn : 0 < n) :
    Outcome a (@sensor n) mode 1 (1-a.gain) := by
  obtain ⟨code,h⟩ := a.nearest
  let t : Tree Unit := .ask () (.leaf (code true)) (.leaf (code false))
  have c : expense a (@sensor n) t = 1 := by
    simp [expense,Law.avg,t,Tree.count,Tree.logbook,(a.dist n).total]
  have r : (a.dist n).risk a.estimate (t.run ∘ sensor) = a.rho^2 - a.gain := by
    have e (s : State n) : t.run (sensor s) = (code (coarse s)).value := by
      simp only [t,Tree.run,sensor]
      by_cases g : coarse s = true
      · simp [g]
      · simp [Bool.eq_false_iff.mpr g]
    simp only [Law.risk,estimate,Function.comp_apply,e,h,← sum_mul,(a.dist n).total,one_mul]
  have v : loss a (@sensor n) t = 1-a.gain := by rw [a.splitLoss hn,r]; ring
  have out : Outcome a (@sensor n) mode (expense a sensor t) (loss a (@sensor n) t) := .tree t
  rwa [c,v] at out

/-- With at least one read the nearest legal estimate is optimal in
either policy. Neither extra queries nor lotteries improve the code. -/
theorem codedPrice (hn : 0 < n) (mode : Policy) {r : ℝ} (hr : 1 ≤ r) :
    Minimum a (@sensor n) mode r (1-a.gain) := by
  refine ⟨⟨1,hr,a.readOnce hn⟩,?_⟩
  intro c u b e
  clear b
  induction e with
  | tree t => exact a.lower hn t
  | mix _ p lo hi _ _ l r =>
    linarith only [mul_le_mul_of_nonneg_left l lo,mul_le_mul_of_nonneg_left r (sub_nonneg.mpr hi)]

private theorem rate (hn : 0 < n) {c u : ℝ} (e : Outcome a (@sensor n) mode c u) :
    1 - c*a.gain ≤ u := by
  induction e with
  | tree t =>
    cases t with
    | leaf q =>
      have z : expense a (@sensor n) (.leaf q) = 0 := by
        simp [expense,Law.avg,Tree.count,Tree.logbook]
      have zt : ∑ s, (a.dist n).mass s * target s * q.value = 0 := by
        apply cancel ⟨0,hn⟩ false
        intro x
        rw [opposite]
        have w : (a.dist n).mass (flip ⟨0,hn⟩ false x) = (a.dist n).mass x := rfl
        rw [w]
        ring
      rw [z,zero_mul,sub_zero,← a.blind n]
      calc
        _ ≤ (a.dist n).risk target 0 + (a.dist n).risk 0 (fun _ => q.value) -
            2 * ∑ s, (a.dist n).mass s * target s * q.value := by
          rw [zt,mul_zero,sub_zero]
          exact le_add_of_nonneg_right ((a.dist n).nonneg _ _)
        _ = _ := by
          simp only [loss,Law.risk,mul_sum,← sum_add_distrib,← sum_sub_distrib]
          apply sum_congr rfl
          intro x _
          simp only [Pi.zero_apply,Function.comp_apply,Tree.run]
          ring
    | ask i l r =>
      let t := Tree.ask i l r
      have h : 1 ≤ expense a (@sensor n) t := by
        rw [← (a.dist n).total]
        apply sum_le_sum
        intro s _
        apply le_mul_of_one_le_right ((a.dist n).pos s).le
        change (1:ℝ) ≤ (t.count (sensor s) : ℝ)
        simp [Tree.count,t,Tree.logbook]
      exact le_trans (sub_le_sub_left (le_mul_of_one_le_left
        (show 0 ≤ a.gain from le_max_left _ _) h) _) (a.lower hn t)
  | mix _ p lo hi _ _ l r =>
    linarith only [mul_le_mul_of_nonneg_left l lo,mul_le_mul_of_nonneg_left r (sub_nonneg.mpr hi)]

/-- Below one expected read, mix the nearest-code tree with zero.
A deterministic nonconstant tree would already spend at least one. -/
theorem fractional (hn : 0 < n) {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1) :
    Minimum a (@sensor n) .lottery r (1-r*a.gain) := by
  constructor
  · have e := Outcome.mix rfl r lo hi (a.readOnce (mode := .lottery) hn) (a.noRead sensor)
    rw [show r*(1-a.gain)+(1-r)*1 = 1-r*a.gain by ring] at e
    exact ⟨_,by simp,e⟩
  intro c u b e
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right b
    (show 0 ≤ a.gain from le_max_left _ _)) _) (a.rate hn e)

end Incidence.Transcript.Parity.Tilt
