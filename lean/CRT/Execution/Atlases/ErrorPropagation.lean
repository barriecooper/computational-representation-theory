module

public import CRT.Execution.Atlases.Dyadic

/-!
# Composing approximation errors

Read an envelope from input to output. Use `accumulate` for a sequence
of estimates or `run_error` when a common invariant also certifies the
first-hit evaluator at each stage.
-/

@[expose] public section

namespace Incidence.AtlasDispatch.ErrorPropagation

open Set

/-- An affine error envelope. The gain acts on the incoming error, and
the defect bounds one stage's own output error. -/
structure Envelope where
  gain : NNReal
  defect : NNReal

/-- Upper bound at a given incoming error. -/
def Envelope.apply (a : Envelope) (e : ℝ) : ℝ := (a.gain : ℝ) * e + a.defect

/-- An exact unit-gain pass through. -/
def Envelope.identity : Envelope := ⟨1, 0⟩

/-- Propagate the first defect through the second gain. -/
def Envelope.then (a b : Envelope) : Envelope :=
  ⟨b.gain * a.gain, b.gain * a.defect + b.defect⟩

/-- Increasing the incoming allowance cannot tighten the output bound. -/
theorem Envelope.monotone (a : Envelope) : Monotone a.apply :=
  fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left h a.gain.property) (le_rfl : (a.defect : ℝ) ≤ a.defect)

/-- The composite bound is successive application in execution order. -/
theorem Envelope.apply_then (a b : Envelope) (e : ℝ) :
    (a.then b).apply e = b.apply (a.apply e) := by
  simp [Envelope.apply, Envelope.then]
  ring

theorem Envelope.then_assoc (a b c : Envelope) :
    (a.then b).then c = a.then (b.then c) := by
  cases a; cases b; cases c
  simp only [Envelope.then, mul_assoc, mul_add, add_assoc]

theorem Envelope.identity_then (a : Envelope) : identity.then a = a := by
  cases a
  simp [identity, Envelope.then]

/-- A final exact pass leaves the certificate unchanged. -/
theorem Envelope.then_identity (a : Envelope) : a.then identity = a := by
  cases a
  simp [identity, Envelope.then]

/-- Combine an execution-ordered list into one gain and defect. -/
def accumulate : List Envelope → Envelope
  | [] => Envelope.identity
  | a :: as => a.then (accumulate as)

/-- Splitting a run at an interface preserves its accumulated envelope. -/
theorem accumulate_append (as bs : List Envelope) :
    accumulate (as ++ bs) = (accumulate as).then (accumulate bs) := by
  induction as with
  | nil => simp [accumulate, Envelope.identity_then]
  | cons a as ih => simp [accumulate, ih, Envelope.then_assoc]

/-- The incoming error is multiplied by every gain. -/
theorem gain_product (as : List Envelope) :
    (accumulate as).gain = (as.map Envelope.gain).prod := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [accumulate, Envelope.then, ih, mul_comm]

/-- Terms of the weighted sum, in execution order. Each local defect is
weighted only by gains of later stages. -/
def defectTerms : List Envelope → List NNReal
  | [] => []
  | a :: as => (as.map Envelope.gain).prod * a.defect :: defectTerms as

/-- The final additive allowance is the sum of propagated defects. -/
theorem defect_sum (as : List Envelope) :
    (accumulate as).defect = (defectTerms as).sum := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [accumulate, Envelope.then, gain_product, ih, defectTerms]

variable {A B C : Type}

theorem series_error [PseudoMetricSpace B] [PseudoMetricSpace C]
    (cs : List (Chart A B)) (ds : List (Chart B C)) (x : A) (ideal : B)
    (exactSecond : B → C) (incoming : ℝ) (a : Envelope)
    (lip : LipschitzWith a.gain exactSecond)
    (first : ∃ y, (dispatch x cs).1 = some y ∧ dist y ideal ≤ incoming)
    (ready : ∀ y, dist y ideal ≤ incoming → ∃ c ∈ ds, c.test y = true)
    (good : ∀ y, dist y ideal ≤ incoming → ∀ c ∈ ds, c.test y = true →
      dist (c.eval y) (exactSecond y) ≤ (a.defect : ℝ)) :
    ∃ z, (series cs ds x).1 = some z ∧ dist z (exactSecond ideal) ≤ a.apply incoming ∧
      cost (series cs ds x) ≤ worstCharge cs + worstCharge ds := by
  obtain ⟨y, hy, herr⟩ := first
  obtain ⟨z, hz, hlocal⟩ := dispatch_approximate ds exactSecond y a.defect (ready y herr) (good y herr)
  refine ⟨z, ?_, ?_, series_cost_le cs ds x⟩
  · rw [series_hit cs ds hy]
    exact hz
  · exact (dist_triangle _ (exactSecond y) _).trans (by
      have h := (lip.dist_le_mul y ideal).trans (mul_le_mul_of_nonneg_left herr a.gain.property)
      unfold Envelope.apply
      linarith)

/-- A scan approximating a single target map in a common state space. -/
structure Stage (X : Type) where
  charts : List (Chart X X)
  exactMap : X → X
  envelope : Envelope

/-- Certified stages preserve the common invariant on both the exact
and computed values. An accepted chart may return a different approximation. -/
structure Stage.Valid {X : Type} [PseudoMetricSpace X] (D : Set X) (s : Stage X) : Prop where
  exact_closed : MapsTo s.exactMap D D
  lip : LipschitzWith s.envelope.gain s.exactMap
  covers : ∀ x ∈ D, ∃ c ∈ s.charts, c.test x = true
  accepted : ∀ x ∈ D, ∀ c ∈ s.charts, c.test x = true →
    c.eval x ∈ D ∧ dist (c.eval x) (s.exactMap x) ≤ (s.envelope.defect : ℝ)

def run {X : Type} (x : X) : List (Stage X) → Option X × List Event
  | [] => (some x, [])
  | s :: ss =>
    let first := dispatch x s.charts
    match first.1 with
    | none => (none, first.2)
    | some y =>
      let rest := run y ss
      (rest.1, first.2 ++ rest.2)

def exactRun {X : Type} (x : X) : List (Stage X) → X
  | [] => x
  | s :: ss => exactRun (s.exactMap x) ss

def runBudget {X : Type} (ss : List (Stage X)) : ℕ :=
  (ss.map fun s => worstCharge s.charts).sum

theorem dispatch_invariant {X : Type} {cs : List (Chart X X)} {x : X} {D : Set X} {y : X}
    (h : (dispatch x cs).1 = some y)
    (closed : ∀ c ∈ cs, c.test x = true → c.eval x ∈ D) : y ∈ D := by
  induction cs with
  | nil => simp [dispatch] at h
  | cons c cs ih =>
    cases ht : c.test x with
    | false =>
      apply ih (by simpa [dispatch, ht] using h)
      exact fun d hd => closed d (List.mem_cons_of_mem _ hd)
    | true =>
      have he : c.eval x = y := by simpa [dispatch, ht] using h
      exact he ▸ closed c (List.mem_cons_self ..) ht

/-- Valid stages preserve the domain and meet both the envelope and work bound. -/
theorem run_error {X : Type} [PseudoMetricSpace X] {D : Set X} (ss : List (Stage X))
    (valid : ∀ s ∈ ss, s.Valid D) {x ideal : X} (hx : x ∈ D) (hi : ideal ∈ D)
    (incoming : ℝ) (hinc : dist x ideal ≤ incoming) :
    ∃ y ∈ D, (run x ss).1 = some y ∧
      dist y (exactRun ideal ss) ≤ (accumulate (ss.map Stage.envelope)).apply incoming ∧
      cost (run x ss) ≤ runBudget ss := by
  induction ss generalizing x ideal incoming with
  | nil =>
    exact ⟨x, hx, rfl, by simpa [run, exactRun, accumulate, Envelope.identity, Envelope.apply] using hinc,
      le_rfl⟩
  | cons s ss ih =>
    have v := valid s (List.mem_cons_self ..)
    obtain ⟨y, hy, hlocal⟩ := dispatch_approximate s.charts s.exactMap x
      s.envelope.defect (v.covers x hx) (fun c hc ht => (v.accepted x hx c hc ht).2)
    have hmem := dispatch_invariant hy (fun c hc ht => (v.accepted x hx c hc ht).1)
    have hstep : dist y (s.exactMap ideal) ≤ s.envelope.apply incoming := by
      refine (dist_triangle _ (s.exactMap x) _).trans ?_
      have hg := (v.lip.dist_le_mul x ideal).trans
        (mul_le_mul_of_nonneg_left hinc s.envelope.gain.property)
      unfold Envelope.apply
      linarith
    obtain ⟨z, hz, hout, he, hc⟩ := ih (fun t ht => valid t (List.mem_cons_of_mem _ ht))
      hmem (v.exact_closed hi) _ hstep
    refine ⟨z, hz, by simpa [run, hy] using hout, ?_, ?_⟩
    · simpa only [List.map_cons, accumulate, Envelope.apply_then, exactRun] using he
    · have hh : cost (run x (s :: ss)) = cost (dispatch x s.charts) + cost (run y ss) := by
        simp [run, hy, cost]
      rw [hh]
      exact Nat.add_le_add (cost_le_worstCharge _ _) hc

/-- Join two independently attempted branches, preserving both traces
even when one branch rejects. -/
def joinRuns {Y Z : Type} (l : Option Y × List Event) (r : Option Z × List Event) :
    Option (Y × Z) × List Event :=
  (l.1.bind fun a => r.1.map (a, ·), l.2 ++ r.2)

/-- An actual fork with one stored intermediate value, read by both
branches. A rejected prefix prevents either branch from running. -/
def fork {Y Z : Type} (cs : List (Chart A B)) (ls : List (Chart B Y)) (rs : List (Chart B Z))
    (x : A) : Option (Y × Z) × List Event :=
  let first := dispatch x cs
  match first.1 with
  | none => (none, first.2)
  | some y =>
    let branches := joinRuns (dispatch y ls) (dispatch y rs)
    (branches.1, first.2 ++ branches.2)

theorem fork_hit {Y Z : Type} (cs : List (Chart A B))
    (ls : List (Chart B Y)) (rs : List (Chart B Z)) {x : A} {y : B}
    (h : (dispatch x cs).1 = some y) :
    fork cs ls rs x = ((joinRuns (dispatch y ls) (dispatch y rs)).1,
      (dispatch x cs).2 ++ (dispatch y ls).2 ++ (dispatch y rs).2) := by
  simp [fork, h, joinRuns, List.append_assoc]

/-- Unfolding executes the identical prefix once per branch. For a hit
the result is shared, but the prefix trace is charged an additional time. -/
theorem fork_unfold {Y Z : Type} (cs : List (Chart A B))
    (ls : List (Chart B Y)) (rs : List (Chart B Z)) {x : A} {y : B}
    (h : (dispatch x cs).1 = some y) :
    (fork cs ls rs x).1 = (joinRuns (series cs ls x) (series cs rs x)).1 ∧
      cost (joinRuns (series cs ls x) (series cs rs x)) =
        cost (fork cs ls rs x) + cost (dispatch x cs) := by
  rw [fork_hit cs ls rs h, series_hit cs ls h, series_hit cs rs h]
  refine ⟨rfl, ?_⟩
  simp [joinRuns, cost, Nat.add_left_comm, Nat.add_comm]

theorem fork_error {Y Z : Type} [PseudoMetricSpace B] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (cs : List (Chart A B)) (ls : List (Chart B Y)) (rs : List (Chart B Z))
    (x : A) (ideal : B) (f : B → Y) (g : B → Z) (incoming : ℝ) (l r : Envelope)
    (hl : LipschitzWith l.gain f) (hr : LipschitzWith r.gain g)
    (first : ∃ y, (dispatch x cs).1 = some y ∧ dist y ideal ≤ incoming)
    (readyL : ∀ y, dist y ideal ≤ incoming → ∃ c ∈ ls, c.test y = true)
    (readyR : ∀ y, dist y ideal ≤ incoming → ∃ c ∈ rs, c.test y = true)
    (goodL : ∀ y, dist y ideal ≤ incoming → ∀ c ∈ ls, c.test y = true →
      dist (c.eval y) (f y) ≤ (l.defect : ℝ))
    (goodR : ∀ y, dist y ideal ≤ incoming → ∀ c ∈ rs, c.test y = true →
      dist (c.eval y) (g y) ≤ (r.defect : ℝ)) :
    ∃ a b, (fork cs ls rs x).1 = some (a, b) ∧
      dist a (f ideal) ≤ l.apply incoming ∧ dist b (g ideal) ≤ r.apply incoming ∧
      cost (fork cs ls rs x) ≤ worstCharge cs + worstCharge ls + worstCharge rs := by
  obtain ⟨y, hy, hdist⟩ := first
  have hf : ∃ z, (dispatch x cs).1 = some z ∧ dist z ideal ≤ incoming := ⟨y, hy, hdist⟩
  obtain ⟨a, ha, hea, _⟩ := series_error cs ls x ideal f incoming l hl hf readyL goodL
  obtain ⟨b, hb, heb, _⟩ := series_error cs rs x ideal g incoming r hr hf readyR goodR
  rw [series_hit cs ls hy] at ha
  rw [series_hit cs rs hy] at hb
  rw [fork_hit cs ls rs hy]
  refine ⟨a, b, by
    have hla : (dispatch y ls).1 = some a := ha
    have hrb : (dispatch y rs).1 = some b := hb
    simp [joinRuns, hla, hrb], hea, heb, ?_⟩
  have h₁ := cost_le_worstCharge x cs
  have h₂ := cost_le_worstCharge y ls
  have h₃ := cost_le_worstCharge y rs
  simp only [cost, List.map_append, List.sum_append] at h₁ h₂ h₃ ⊢
  omega

/-- A finite-horizon invariant. For a contraction with gain L < 1 and
uniform defect δ one may choose a cap at least δ/(1-L). -/
theorem cap_invariant (as : List Envelope) (cap : ℝ) (incoming : ℝ)
    (h : incoming ≤ cap) (step : ∀ a ∈ as, a.apply cap ≤ cap) :
    (accumulate as).apply incoming ≤ cap := by
  induction as generalizing incoming with
  | nil => simpa [accumulate, Envelope.identity, Envelope.apply] using h
  | cons a as ih =>
    rw [accumulate, Envelope.apply_then]
    exact ih (a.apply incoming) ((a.monotone h).trans (step a (List.mem_cons_self ..)))
      (fun b hb => step b (List.mem_cons_of_mem _ hb))

theorem contraction_cap (a : Envelope) (h : (a.gain : ℝ) < 1) :
    a.apply ((a.defect : ℝ) / (1 - (a.gain : ℝ))) ≤
      (a.defect : ℝ) / (1 - (a.gain : ℝ)) := by
  have hn : (1 : ℝ) - a.gain ≠ 0 := by linarith
  unfold Envelope.apply
  apply le_of_eq
  field_simp
  ring

end Incidence.AtlasDispatch.ErrorPropagation
