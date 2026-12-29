module

public import CRT.Algebraic.Observation.CodedSensor

/-! # Which purchase wins at five units?

Keep the acquisition and emission charges from the worst-depth
experiment. The only variable part of the price is now mean reads.
At six signs, changing the law alone reverses the optimal purchase
with a sharp tie at q = 7/17.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Parity.Tilt
variable (a : Tilt) {n : ℕ}

/-- Fine gain at one expected read, depending on the seed convention. -/
def rawGain (n : ℕ) : Policy → ℝ
  | .fixed => 0
  | .lottery => 1 / n

/-- Legal risks at total five. Reserve the acquisition and emission
before offering the remaining allowance to a single purchased reader. -/
def feasible (n : ℕ) (m : Policy) (p : Purchase) (u : ℝ) :=
  start .metered p ≤ 5 ∧
    match p with
    | .abstain => u = 1
    | .raw => ∃ c ≤ (5:ℝ) - start .metered .raw, Outcome a (@fine n) m c u
    | .noisy => ∃ c ≤ (5:ℝ) - start .metered .noisy, Outcome a (@sensor n) m c u
    | .both => ∃ c ≤ (5:ℝ) - start .metered .both, Outcome a (@joint n) m c u

/-- An affordable strategy that beats or ties every affordable competitor. -/
def optimal (n : ℕ) (m : Policy) (p : Purchase) :=
  ∃ u, a.feasible n m p u ∧ ∀ j v, a.feasible n m j v → u ≤ v

private theorem rawPrice (hn : 2 ≤ n) (m : Policy) :
    Minimum a (@fine n) m 1 (1-rawGain n m) := by
  cases m with
  | fixed => simpa [rawGain] using a.fixedPrice hn
  | lottery =>
    have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have b : (1:ℝ) / n ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one h
    simpa only [rawGain,min_eq_right b] using
      a.lotteryPrice (n := n) (by omega) (show (0:ℝ) ≤ 1 by norm_num)

/-- Exact optimal purchases including the abstention and package ties. -/
theorem decision (hn : 2 ≤ n) (m : Policy) (p : Purchase) :
    a.optimal n m p ↔
      match p with
      | .abstain => a.gain = 0 ∧ rawGain n m = 0
      | .raw => a.gain ≤ rawGain n m
      | .noisy => rawGain n m ≤ a.gain
      | .both => False := by
  have f := a.rawPrice hn m
  have c := a.codedPrice (n := n) (by omega) m le_rfl
  have F : a.feasible n m .raw (1-rawGain n m) := by
    norm_num [feasible,start]
    exact f.attain
  have C : a.feasible n m .noisy (1-a.gain) := by
    norm_num [feasible,start]
    exact c.attain
  have g : 0 ≤ a.gain := le_max_left _ _
  have r : 0 ≤ rawGain n m := by cases m <;> simp [rawGain]
  have bound (j : Purchase) (v : ℝ) (e : a.feasible n m j v) :
      1 - max a.gain (rawGain n m) ≤ v := by
    have x := le_max_left a.gain (rawGain n m)
    have y := le_max_right a.gain (rawGain n m)
    cases j <;> norm_num [feasible,start] at e
    · linarith
    · obtain ⟨b,h,k⟩ := e
      linarith [c.lower b v h k]
    · obtain ⟨b,h,k⟩ := e
      linarith [f.lower b v h k]
  constructor
  · rintro ⟨u,e,h⟩
    have l := h _ _ F
    have k := h _ _ C
    cases p <;> norm_num [feasible,start] at e
    · constructor <;> linarith
    · obtain ⟨b,d,w⟩ := e
      linarith [c.lower b u d w]
    · obtain ⟨b,d,w⟩ := e
      linarith [f.lower b u d w]
  cases p with
  | abstain =>
    rintro ⟨x,y⟩
    exact ⟨1,by norm_num [feasible,start],by simpa [x,y] using bound⟩
  | noisy => intro h; exact ⟨_,C,by rwa [max_eq_left h] at bound⟩
  | raw => intro h; exact ⟨_,F,by rwa [max_eq_right h] at bound⟩
  | both => simp

/-- The critical tilt for the six-sign lottery. Below it the noisy
sign wins, above it the scan lottery wins, at equality both win. -/
theorem switch (p : Purchase) :
    a.optimal 6 .lottery p ↔
      (p = .noisy ∧ a.q ≤ 7/17) ∨ (p = .raw ∧ 7/17 ≤ a.q) := by
  have z := a.pos
  have h : 0 < 1 + a.q := by positivity
  have small : a.gain ≤ 1/6 ↔ 7/17 ≤ a.q := by
    simp only [gain,max_le_iff]
    have e := (div_le_iff₀ h (a := 5/12) (b := 1-a.q))
    unfold rho
    constructor
    · intro b; linarith [e.mp (by linarith [b.2.1])]
    · intro b
      have := e.mpr (by linarith)
      exact ⟨by norm_num,by constructor <;> linarith⟩
  have big : 1/6 ≤ a.gain ↔ a.q ≤ 7/17 := by
    simp only [gain,le_max_iff]
    have e := (le_div_iff₀ h (a := 5/12) (b := 1-a.q))
    unfold rho
    constructor
    · intro b
      apply (show 5/12 ≤ (1-a.q)/(1+a.q) → a.q ≤ 7/17 from fun t => by linarith [e.mp t])
      rcases b with b|b|b <;> linarith
    · intro b; exact .inr (.inl (by linarith [e.mpr (by linarith)]))
  rw [a.decision (by decide)]
  cases p <;> norm_num [rawGain,small,big]

/-- The original law, intermediate law and counting control, with
the same purchases, codebook and lottery convention. -/
theorem examples (p : Purchase) :
    (optimal ⟨1/3,by norm_num,by norm_num⟩ 6 .lottery p ↔ p = .noisy) ∧
    (optimal ⟨7/17,by norm_num,by norm_num⟩ 6 .lottery p ↔ p = .noisy ∨ p = .raw) ∧
    (optimal ⟨5/11,by norm_num,by norm_num⟩ 6 .lottery p ↔ p = .raw) ∧
    (optimal ⟨1,by norm_num,le_rfl⟩ 6 .lottery p ↔ p = .raw) := by
  norm_num [switch]

/-- At the very same intermediate law, withdrawing the independent
seed changes the winner back to the noisy sign. -/
theorem withoutSeed (p : Purchase) :
    optimal ⟨5/11,by norm_num,by norm_num⟩ 6 .fixed p ↔ p = .noisy := by
  rw [decision _ (by decide)]
  cases p <;> norm_num [rawGain,gain,rho]

end Incidence.Transcript.Parity.Tilt
