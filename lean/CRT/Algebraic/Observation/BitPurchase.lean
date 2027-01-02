module

public import CRT.Algebraic.Observation.TapeLottery

/-!
# Which purchase wins with paid access to randomness?

Each family implements one purchase. The one-read allowance left
after acquisition and emission is multiplied by the number of tapes.
Compare all competitors via their largest attainable gains.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Parity.Paid
open Finset

open Fair
variable {d n : ℕ} {I : Type}

/-- A fixed single purchase with at most one expected read, measured in tape totals. -/
def gains (a : Tilt) (o : State n → I → Bool) (d : ℕ) :=
  {r | ∃ f : Tape d → Tree I, cost a o f ≤ 2^d ∧ reward a o f = r}

/-- The noisy optimum needs no draws. Even granting more reads to individual
tapes cannot improve its lower bound on loss. -/
theorem noisy (a : Tilt) (hn : 0 < n) (d : ℕ) :
    IsGreatest (gains a (@sensor n) d) (2^d * a.gain) := by
  obtain ⟨c,h,e⟩ := (a.codedPrice hn .fixed (le_refl 1)).attain
  constructor
  · generalize hu : 1-a.gain = u at e
    cases e with
    | mix m => contradiction
    | tree t =>
      refine ⟨fun _ => t,?_,?_⟩
      · simp only [cost,sum_const,card_univ,size,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
        exact mul_le_of_le_one_right (by positivity) h
      · simp [reward,← hu]
  · rintro r ⟨f,_,rfl⟩
    have b (u : Tape d) : 1 - loss a (@sensor n) (f u) ≤ a.gain := by
      have m := (a.codedPrice hn .fixed (le_max_left 1 (expense a (@sensor n) (f u)))).lower
        _ _ (le_max_right _ _) (.tree (f u))
      linarith
    simpa [reward] using sum_le_sum (s := univ) (fun u _ => b u)

/-- At odds five to eleven, the first strict win over noisy occurs at three
bits. Two bits tie. The second component excludes every smaller cap. -/
theorem switch (a : Tilt) (q : a.q = 5/11) :
    IsGreatest (gains a (@fine 6) 2) (2^2 * a.gain) ∧
    (∀ d < 3, ∀ r ∈ gains a (@fine 6) d, r ≤ 2^d * a.gain) ∧
    ∃ r ∈ gains a (@fine 6) 3, 2^3 * a.gain < r := by
  have e : a.gain = 1/8 := by norm_num [Tilt.gain,Tilt.rho,q]
  have t : IsGreatest (gains a (@fine 6) 2) (2^2 * a.gain) := by
    norm_num [gains,e]
    exact two a
  refine ⟨t,?_,?_⟩
  · intro k hk r hr
    by_cases w : k = 2
    · subst k; exact t.2 hr
    obtain ⟨f,c,rfl⟩ := hr
    obtain ⟨g,p,b⟩ := band a (by decide) f
    have small : (2:ℝ)^k ≤ 2 := by
      have : k = 0 ∨ k = 1 := by omega
      rcases this with h|h <;> rw [h] <;> norm_num
    have pos : (0:ℝ) < 2^k := by positivity
    rw [e]
    norm_num at b
    by_cases z : (starts f).card = 0
    · rw [z,Nat.cast_zero] at p
      linarith
    · have lo : (1:ℝ) ≤ (starts f).card := by
        exact_mod_cast (show 1 ≤ (starts f).card by omega)
      linarith
  · obtain ⟨f,c,g⟩ := three a
    exact ⟨17/16,⟨f,by norm_num; exact c,g⟩,by rw [e]; norm_num⟩

/-- The free tie is lost at every finite cap, uniformly over the fine frontier. -/
theorem strict (a : Tilt) (q : a.q = 7/17) (r : ℝ) (h : r ∈ gains a (@fine 6) d) :
    r < 2^d * a.gain := by
  have e : a.gain = 1/6 := by norm_num [Tilt.gain,Tilt.rho,q]
  have miss : ¬ 6 ∣ 2^d := by
    intro k
    have m : 3 ∣ 2^d := dvd_trans (by decide : 3 ∣ 6) k
    exact (by decide : ¬ 3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow m)
  obtain ⟨f,c,rfl⟩ := h
  have b := gap a (by decide) f c miss
  rw [e]
  norm_num at b
  linarith

end Incidence.Transcript.Parity.Paid
