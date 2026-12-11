module

public import CRT.Execution.Atlases.ErrorPropagation
public import CRT.Examples.Complexity.Escape
public import CRT.Representations.Sections.BoundedApproximation
public import CRT.Algebraic.Geometry.Results.ApproximateLaurent

@[expose] public section

namespace Incidence.AtlasDispatch.Dyadic

open Set ErrorPropagation

/-- The downstream port decodes the actual emitted packet at the same
precision. This bridge preserves the source trace. -/
def decodedChart (p w : ℕ) : Chart (ℕ × ℕ) ℚ :=
  let c := chart p w
  ⟨c.test, interpret ∘ c.eval, c.testCharge, c.evalCharge, c.testStorage, c.evalStorage⟩

theorem decoded_run (p w : ℕ) (x : ℕ × ℕ) :
    dispatch x [decodedChart p w] = ((run p w x).1.map interpret, (run p w x).2) := by
  unfold run
  cases h : (chart p w).test x <;> simp [dispatch, decodedChart, h]

def accepted : Set ℚ := {y | 1 / 4 ≤ y ∧ y < 1}

/-- A supplied rational affine second stage. The comparison and affine
evaluation use an explicit unit-operation tariff independent of the first stage. -/
def affineChart (up : Bool) : Chart ℚ ℚ :=
  ⟨fun y => decide (1 / 4 ≤ y ∧ y < 1), fun y =>
    if up then 2 * y + 1 / 16 else 2 * y - 1 / 16, 2, 2, 2, 2⟩

def affinePipeline (p w : ℕ) (up : Bool) (x : ℕ × ℕ) :=
  series [decodedChart p w] [affineChart up] x

theorem affine_error (up : Bool) (q r : ℚ) (ε : ℝ) (h : dist q r ≤ ε) :
    dist ((affineChart up).eval q) (2 * r) ≤ 2 * ε + 1 / 16 := by
  have hm : dist (2 * q) (2 * r) ≤ 2 * ε := by
    simp only [Rat.dist_eq, Rat.cast_mul, Rat.cast_ofNat] at h ⊢
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hd : dist ((affineChart up).eval q) (2 * q) ≤ 1 / 16 := by
    rw [Rat.dist_eq]
    cases up
    · change |((2 * q - 1 / 16 : ℚ) : ℝ) - ((2 * q : ℚ) : ℝ)| ≤ _
      have he : ((2 * q - 1 / 16 : ℚ) : ℝ) - ((2 * q : ℚ) : ℝ) = -(1 / 16) := by
        push_cast
        ring
      rw [he, abs_neg, abs_of_nonneg (by positivity)]
    · change |((2 * q + 1 / 16 : ℚ) : ℝ) - ((2 * q : ℚ) : ℝ)| ≤ _
      have he : ((2 * q + 1 / 16 : ℚ) : ℝ) - ((2 * q : ℚ) : ℝ) = 1 / 16 := by
        push_cast
        ring
      rw [he, abs_of_nonneg (by positivity)]
  exact (dist_triangle _ (2 * q) _).trans (by linarith)

theorem pipeline_correct (p w : ℕ) (up : Bool) {x : ℕ × ℕ}
    (hx : x ∈ domain w) (margin : (1 / 4 : ℚ) + 1 / 2 ^ p ≤ ratio x) :
    ∃ z, (affinePipeline p w up x).1 = some z ∧
      dist z (2 * ratio x) ≤ 2 * ((1 : ℝ) / 2 ^ p) + 1 / 16 ∧
      cost (affinePipeline p w up x) = testCharge w + evaluationCharge p w + 4 := by
  let q := interpret (packet p x)
  have hratio : x.1 < x.2 := hx.2
  obtain ⟨h₀, h₁⟩ := floor_error p hratio
  have hqlo : 1 / 4 ≤ q := by dsimp [q]; linarith
  have hqhi : q < 1 := by
    have hb : (0 : ℚ) < (x.2 : ℚ) := by exact_mod_cast Nat.zero_lt_of_lt hratio
    have hn : (x.1 : ℚ) < (x.2 : ℚ) := by exact_mod_cast hratio
    have hr : ratio x < 1 := (div_lt_one hb).mpr hn
    dsimp [q]
    linarith
  have hdec : (dispatch x [decodedChart p w]).1 = some q := by
    rw [decoded_run, run_hit p w hx]
    rfl
  have htest : (affineChart up).test q = true := by
    exact decide_eq_true ⟨hqlo, hqhi⟩
  have hdist : dist q (ratio x) ≤ (1 : ℝ) / 2 ^ p := by
    rw [dist_comm, Rat.dist_eq, abs_of_nonneg (by exact_mod_cast h₀)]
    have hq : ratio x - q ≤ (1 : ℚ) / 2 ^ p := h₁.le
    have hr := (Rat.cast_le (K := ℝ)).mpr hq
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using hr
  refine ⟨(affineChart up).eval q, ?_, affine_error up q (ratio x) _ hdist, ?_⟩
  · unfold affinePipeline
    rw [series_hit _ _ hdec]
    simp [dispatch, htest]
  · unfold affinePipeline
    rw [series_cost_of_hit _ _ hdec, decoded_run, run_hit p w hx]
    simp only [dispatch, htest]
    simp [cost, Event.charge, affineChart, Nat.add_assoc]

/-- The ideal ratio 1/3 lies in the second domain. At precision one its
encoded lower approximation is zero, so the second stage actually misses. -/
theorem boundary_control :
    (affinePipeline 1 2 true (1, 3)).1 = none ∧
      (affinePipeline 1 2 true (1, 3)).2 =
        [.tested true (testCharge 2), .evaluated (evaluationCharge 1 2), .tested false 2] ∧
      (affinePipeline 2 2 true (1, 3)).1 = some (9 / 16) ∧
      (affinePipeline 2 2 false (1, 3)).1 = some (7 / 16) := by
  decide +kernel

theorem opposed_bias_mean (q : ℚ) :
    ((affineChart true).eval q + (affineChart false).eval q) / 2 = 2 * q := by
  simp only [affineChart, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem fork_control :
    (fork [decodedChart 2 2] [affineChart true] [affineChart false] (1, 3)).1 =
      some (9 / 16, 7 / 16) ∧
    cost (fork [decodedChart 2 2] [affineChart true] [affineChart false] (1, 3)) = 32 ∧
    cost (joinRuns (affinePipeline 2 2 true (1, 3))
      (affinePipeline 2 2 false (1, 3))) = 56 := by decide +kernel

/-- For 1/3, no dyadic result of any precision is exact. The factor
one in the numerator gives a lower bound independent of the precision. -/
theorem third_lower (p : ℕ) :
    (1 : ℚ) / (3 * 2 ^ p) ≤ ratio (1, 3) - interpret (packet p (1, 3)) := by
  rw [floor_error_formula p (show (1 : ℕ) < 3 by decide)]
  have hg : Nat.Coprime 3 (2 ^ p) := (show Nat.Coprime 3 2 by decide).pow_right _
  have hn : ¬ 3 ∣ 2 ^ p := by
    intro hd
    have he := Nat.gcd_eq_left_iff_dvd.mpr hd
    exact (by decide : (3 : ℕ) ≠ 1) (he.symm.trans hg)
  have hm : 1 ≤ 2 ^ p % 3 :=
    Nat.pos_of_ne_zero (fun he => hn (Nat.dvd_of_mod_eq_zero he))
  simp only [one_mul, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)

theorem third_ne_exact (p : ℕ) : interpret (packet p (1, 3)) ≠ ratio (1, 3) := by
  intro h
  have he := third_lower p
  rw [h, sub_self] at he
  exact (not_le_of_gt (by positivity : (0 : ℚ) < 1 / (3 * 2 ^ p))) he

def tolerance (n : ℕ) : ℚ := 1 / (3 * 2 ^ n)

def precisionBudget (k : ℕ) : Set ℕ :=
  {n | ∃ p ≤ k, ratio (1, 3) - interpret (packet p (1, 3)) ≤ tolerance n}

theorem precisionBudget_mono : Monotone precisionBudget := by
  intro k l h n hn
  obtain ⟨p, hp, he⟩ := hn
  exact ⟨p, hp.trans h, he⟩

theorem precision_budget_bounds (n k : ℕ) :
    (n + 2 ≤ k → n ∈ precisionBudget k) ∧ (n ∈ precisionBudget k → n ≤ k) := by
  constructor
  · intro h
    refine ⟨n + 2, h, (floor_error (n + 2) (show (1 : ℕ) < 3 by decide)).2.le.trans ?_⟩
    unfold tolerance
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add]
    ring_nf
    have hp : (0 : ℚ) ≤ (2 : ℚ) ^ n := by positivity
    linarith
  · rintro ⟨p, hp, he⟩
    by_contra! hn
    have hnp : p < n := hp.trans_lt hn
    have hpow : (2 : ℚ) ^ p < (2 : ℚ) ^ n := pow_lt_pow_right₀ (by norm_num) hnp
    have hlt : tolerance n < (1 : ℚ) / (3 * 2 ^ p) := by
      unfold tolerance
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact not_lt_of_ge ((third_lower p).trans he) hlt

theorem precision_payload (n p : ℕ)
    (he : ratio (1, 3) - interpret (packet p (1, 3)) ≤ tolerance n) :
    n ≤ (packet p (1, 3)).length ∧
      testCharge 2 + evaluationCharge n 2 ≤ cost (run p 2 (1, 3)) := by
  have hn := (precision_budget_bounds n p).2 ⟨p, le_rfl, he⟩
  refine ⟨by simpa [packet] using hn, ?_⟩
  rw [run_cost p 2 (by exact (show Fits 2 (1, 3) ∧ (1 : ℕ) < 3 by decide) : (1, 3) ∈ domain 2)]
  unfold evaluationCharge
  omega

/-- A constructive precision generator. Its guaranteed payload is
within two bits of the lower bound for this protocol. -/
def scheduled (n : ℕ) := run (n + 2) 2 (1, 3)

theorem scheduled_accuracy (n : ℕ) :
    ∃ bits, (scheduled n).1 = some bits ∧ bits.length = n + 2 ∧
      ratio (1, 3) - interpret bits ≤ tolerance n := by
  have hp : (1, 3) ∈ domain 2 := (show Fits 2 (1, 3) ∧ (1 : ℕ) < 3 by decide)
  have hpw : (1 : ℚ) / 2 ^ (n + 2) ≤ tolerance n := by
    unfold tolerance
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add]
    ring_nf
    have hn : (0 : ℚ) ≤ (2 : ℚ) ^ n := by positivity
    linarith
  refine ⟨packet (n + 2) (1, 3), ?_, NativePost.Bits.binary_length .., ?_⟩
  · rw [scheduled, run_hit _ _ hp]
  · exact (floor_error _ (show (1 : ℕ) < 3 by decide)).2.le.trans hpw

open CRT.Escape

theorem precision_escape :
    filtrationLocus (fun n : ℕ => (n : OnePoint ℕ)) precisionBudget = {OnePoint.infty} := by
  have b₁ : ∀ k, ({n : ℕ | n ≤ k} : Set ℕ)ᶜ ⊆ (precisionBudget k)ᶜ :=
    fun k _ hn he => hn ((precision_budget_bounds _ k).2 he)
  have b₂ : ∀ k, (precisionBudget (k + 2))ᶜ ⊆ ({n : ℕ | n ≤ k} : Set ℕ)ᶜ :=
    fun k _ hn he => hn ((precision_budget_bounds _ _).1 (Nat.add_le_add_right he 2))
  have he : filtrationLocus (fun n : ℕ => (n : OnePoint ℕ))
      (fun k => {n : ℕ | n ≤ k}) = {OnePoint.infty} := by
    have htail (k : ℕ) : ({n : ℕ | n ≤ k} : Set ℕ)ᶜ = tail id k :=
      Set.ext fun n => (show ¬ n ≤ k ↔ k < n from not_le)
    simpa only [filtrationLocus, htail, locus, closedTail] using Examples.nat_onePoint_escape
  rw [← he]
  apply Subset.antisymm
  · intro x hx
    exact mem_iInter.mpr fun k => closure_mono (image_mono (b₂ k)) (mem_iInter.mp hx (k + 2))
  · intro x hx
    exact mem_iInter.mpr fun k => closure_mono (image_mono (b₁ k)) (mem_iInter.mp hx k)


end Incidence.AtlasDispatch.Dyadic

namespace Incidence.ChartObstruction

open Set CRT.Escape
open scoped ENat

noncomputable section

def unitMark (n : ℕ) : (weightedLaurent 3).LocalPairs :=
  markedRows 3 0 (Polynomial.monomial n 1, 0)

def repairBudget (ε : ℝ) (k : ℕ) : Set ℕ :=
  {n | ResidualWithin 3 k (unitMark n) ε}

theorem marked_repair_escape (ε : ℝ) (he : 0 ≤ ε) :
    filtrationLocus (fun n : ℕ => (n : OnePoint ℕ)) (repairBudget ε) =
      if ε < 1 then {OnePoint.infty} else ∅ := by
  by_cases h : ε < 1
  · have htail (k : ℕ) : (repairBudget ε k)ᶜ = tail id k := by
      ext n
      change ¬ ResidualWithin 3 k (unitMark n) ε ↔ k < n
      rw [unitMark, monomial_residual_threshold (by decide) k n he,
        or_iff_left (not_le_of_gt h)]
      exact not_le
    rw [ite_eq_left h]
    simpa only [filtrationLocus, htail, locus, closedTail] using Examples.nat_onePoint_escape
  · rw [ite_eq_right h]
    apply (filtrationLocus_eq_empty_iff_uniform_budget _ (budget := repairBudget ε)
      (fun _ _ h _ hn => residual_mono h le_rfl hn)).mpr
    exact ⟨0, eq_univ_of_forall fun n =>
      (monomial_residual_threshold (by decide) 0 n he).mpr (Or.inr (le_of_not_gt h))⟩

end

end Incidence.ChartObstruction

namespace Incidence.AtlasExamples

open Set
open scoped BoundedContinuousFunction

/-- Positive constant outputs on the entire real line. This gives a
noncompact test of the uniform topology and excludes exact attainment at zero. -/
def positiveRealConstants : WitnessClass ℝ ℝ where
  Template := {r : ℝ // 0 < r}
  cost _ := 0
  realizes r D f := ∀ x ∈ D, r.val = f x
  restrict h hr := fun x hx => hr x (h hx)
  congr h hr := fun x hx => (hr x hx).trans (h hx)

theorem unbounded_domain_border :
    BoundedContinuousFunction.const (↑(univ : Set ℝ)) (0 : ℝ) ∈
      closure (positiveRealConstants.boundedImage (univ : Set ℝ) 0) ∧
    ¬ positiveRealConstants.Within univ (fun _ => 0) 0 := by
  constructor
  · apply (positiveRealConstants.bounded_closure_iff univ (fun _ => 0) 0 _ (fun _ => rfl) ?_).mp
    · intro ε he
      refine ⟨⟨ε / 2, by positivity⟩, ⟨fun _ => ε / 2, fun _ _ => rfl, fun _ _ => ?_⟩, le_rfl⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      linarith
    · rintro g ⟨r, hg, _⟩
      have h : (fun x : ↑(univ : Set ℝ) => g x.val) = fun _ => r.val := by
        funext x
        exact (hg x.val x.property).symm
      rw [h]
      exact continuous_const
  · rintro ⟨r, hr, _⟩
    exact r.property.ne' (hr 0 (mem_univ 0))

end Incidence.AtlasExamples
