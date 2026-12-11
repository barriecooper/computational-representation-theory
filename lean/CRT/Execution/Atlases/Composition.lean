module

public import CRT.Execution.Atlases.Dispatch
public import CRT.Representations.Sections.Approximation

@[expose] public section

namespace Incidence.AtlasDispatch

open Set

variable {A B E : Type}

/-- A failed first scan stops the pipeline. A failed second scan retains
the trace of the successful first stage as well as all second-stage tests. -/
def series (cs : List (Chart A B)) (ds : List (Chart B E)) (x : A) : Option E × List Event :=
  let first := dispatch x cs
  match first.1 with
  | none => (none, first.2)
  | some y =>
    let second := dispatch y ds
    (second.1, first.2 ++ second.2)

theorem series_hit (cs : List (Chart A B)) (ds : List (Chart B E)) {x : A} {y : B}
    (h : (dispatch x cs).1 = some y) :
    series cs ds x = ((dispatch y ds).1, (dispatch x cs).2 ++ (dispatch y ds).2) := by
  simp [series, h]

theorem series_cost_of_hit (cs : List (Chart A B)) (ds : List (Chart B E)) {x : A} {y : B}
    (h : (dispatch x cs).1 = some y) :
    cost (series cs ds x) = cost (dispatch x cs) + cost (dispatch y ds) := by
  rw [series_hit cs ds h]
  simp [cost]

theorem series_cost_le (cs : List (Chart A B)) (ds : List (Chart B E)) (x : A) :
    cost (series cs ds x) ≤ worstCharge cs + worstCharge ds := by
  cases h : (dispatch x cs).1 with
  | none =>
    have he : cost (series cs ds x) = cost (dispatch x cs) := by simp [series, h, cost]
    rw [he]
    exact (cost_le_worstCharge x cs).trans (Nat.le_add_right ..)
  | some y =>
    rw [series_cost_of_hit cs ds h]
    exact Nat.add_le_add (cost_le_worstCharge x cs) (cost_le_worstCharge y ds)

theorem series_correct {cs : List (Chart A B)} {ds : List (Chart B E)} {D : Set A}
    {R : Set B} {f : A → B} {g : B → E} (hc : Implements cs D f)
    (hd : Implements ds R g) (him : MapsTo f D R) (x : D) :
    (series cs ds x.val).1 = some (g (f x.val)) := by
  rw [series_hit cs ds (hc.total x)]
  exact hd.total ⟨f x.val, him x.property⟩

theorem series_second_miss {cs : List (Chart A B)} {ds : List (Chart B E)} {R : Set B}
    {g : B → E} (hd : Implements ds R g) {x : A} {y : B}
    (h : (dispatch x cs).1 = some y) (hy : y ∉ R) :
    series cs ds x = (none, (dispatch x cs).2 ++ (dispatch y ds).2) := by
  rw [series_hit cs ds h, hd.outside hy]

/-- Flatten the two scans by testing the second patch at the first
evaluator's output. The test tariff is an upper bound that pays for both
tests and the first evaluation even when the left test rejects. On a hit
the evaluator recomputes the intermediate value. -/
def paired (c : Chart A B) (d : Chart B E) : Chart A E :=
  ⟨fun x => c.test x && d.test (c.eval x), d.eval ∘ c.eval,
    c.testCharge + c.evalCharge + d.testCharge, c.evalCharge + d.evalCharge,
    c.testStorage + c.evalStorage + d.testStorage, c.evalStorage + d.evalStorage⟩

def flatten (cs : List (Chart A B)) (ds : List (Chart B E)) : List (Chart A E) :=
  cs.flatMap fun c => ds.map (paired c)

theorem flatten_implements {cs : List (Chart A B)} {ds : List (Chart B E)}
    {D : Set A} {R : Set B} {f : A → B} {g : B → E}
    (hc : Implements cs D f) (hd : Implements ds R g) (him : MapsTo f D R) :
    Implements (flatten cs ds) D (g ∘ f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, hcm, hct⟩ := hc.covers x hx
    obtain ⟨d, hdm, hdt⟩ := hd.covers (f x) (him hx)
    exact ⟨paired c d, List.mem_flatMap.mpr ⟨c, hcm, List.mem_map.mpr ⟨d, hdm, rfl⟩⟩,
      by simp [paired, hct, hc.correct c hcm x hct, hdt]⟩
  · intro e hem x ht
    obtain ⟨c, hm, hh⟩ := List.mem_flatMap.mp hem
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hh
    exact hc.sound c hm x (Bool.and_eq_true_iff.mp ht).1
  · intro e hem x ht
    obtain ⟨c, hcm, hh⟩ := List.mem_flatMap.mp hem
    obtain ⟨d, hdm, rfl⟩ := List.mem_map.mp hh
    obtain ⟨hct, hdt⟩ := Bool.and_eq_true_iff.mp ht
    exact (hd.correct d hdm (c.eval x) hdt).trans (congrArg g (hc.correct c hcm x hct))

theorem flatten_series_output {cs : List (Chart A B)} {ds : List (Chart B E)}
    {D : Set A} {R : Set B} {f : A → B} {g : B → E}
    (hc : Implements cs D f) (hd : Implements ds R g) (him : MapsTo f D R) (x : D) :
    (dispatch x.val (flatten cs ds)).1 = (series cs ds x.val).1 :=
  ((flatten_implements hc hd him).total x).trans (series_correct hc hd him x).symm

/-- This counts only attempted pair tests, plus the successful pair evaluator. -/
theorem flatten_cost_le (cs : List (Chart A B)) (ds : List (Chart B E)) (x : A)
    (T V : ℕ) (hT : ∀ c ∈ cs, ∀ d ∈ ds, (paired c d).testCharge ≤ T)
    (hV : ∀ c ∈ cs, ∀ d ∈ ds, (paired c d).evalCharge ≤ V) :
    cost (dispatch x (flatten cs ds)) ≤ (flatten cs ds).length * T + V := by
  apply (cost_le_worstCharge x _).trans
  have bound (l : List (Chart A E)) (ht : ∀ e ∈ l, e.testCharge ≤ T)
      (he : ∀ e ∈ l, e.evalCharge ≤ V) : worstCharge l ≤ l.length * T + V := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons e es ih =>
      have hr := ih (fun d hd => ht d (List.mem_cons_of_mem _ hd))
        (fun d hd => he d (List.mem_cons_of_mem _ hd))
      have hm : max e.evalCharge (worstCharge es) ≤ es.length * T + V :=
        max_le ((he e (List.mem_cons_self ..)).trans (Nat.le_add_left ..)) hr
      have hh := Nat.add_le_add (ht e (List.mem_cons_self ..)) hm
      simp only [worstCharge, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  apply bound
  · intro e he
    obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    exact hT c hc d hd
  · intro e he
    obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    exact hV c hc d hd

theorem dispatch_approximate {Y : Type} [PseudoMetricSpace Y] (cs : List (Chart A Y))
    (f : A → Y) (x : A) (ε : ℝ) (cover : ∃ c ∈ cs, c.test x = true)
    (good : ∀ c ∈ cs, c.test x = true → dist (c.eval x) (f x) ≤ ε) :
    ∃ y, (dispatch x cs).1 = some y ∧ dist y (f x) ≤ ε := by
  induction cs with
  | nil => simp at cover
  | cons c cs ih =>
    cases h : c.test x with
    | true => exact ⟨c.eval x, by simp [dispatch, h], good c (List.mem_cons_self ..) h⟩
    | false =>
      have hh : ∃ d ∈ cs, d.test x = true := by
        obtain ⟨d, hd, ht⟩ := cover
        rcases List.mem_cons.mp hd with rfl | hd
        · simp [h] at ht
        · exact ⟨d, hd, ht⟩
      simpa [dispatch, h] using ih hh (fun d hd => good d (List.mem_cons_of_mem _ hd))

/-- A fixed comparison language. Each instruction is one primitive test
or literal return. Literal sizes and indexed access costs use a word tariff. -/
inductive Test
  | below (n : ℕ)
  | equal (n : ℕ)
  | reject
  deriving DecidableEq, Repr

def Test.run : Test → ℕ → Bool
  | .below n, x => decide (x < n)
  | .equal n, x => decide (x = n)
  | .reject, _ => false

def Test.words : Test → ℕ
  | .reject => 1
  | _ => 2

inductive Evaluator
  | literal (value : ℚ)
  deriving DecidableEq, Repr

def Evaluator.run : Evaluator → ℕ → ℚ
  | .literal q, _ => q

def Evaluator.words : Evaluator → ℕ
  | .literal _ => 2

/-- Each pair of references selects a test and an evaluator from arrays.
The event tariff includes a reference access as well as the primitive. -/
structure Table where
  tests : Array Test
  evaluators : Array Evaluator
  refs : List (Fin tests.size × Fin evaluators.size)

def Table.chart (t : Table) (r : Fin t.tests.size × Fin t.evaluators.size) : Chart ℕ ℚ :=
  let p := t.tests[r.1]
  let q := t.evaluators[r.2]
  ⟨p.run, q.run, 2, 2, p.words, q.words⟩

def Table.expanded (t : Table) : List (Chart ℕ ℚ) := t.refs.map t.chart

def Table.runRefs (t : Table) (x : ℕ) :
    List (Fin t.tests.size × Fin t.evaluators.size) → Option ℚ × List Event
  | [] => (none, [])
  | r :: rs =>
    match t.tests[r.1].run x with
    | true => (some (t.evaluators[r.2].run x), [.tested true 2, .evaluated 2])
    | false =>
      let next := t.runRefs x rs
      (next.1, .tested false 2 :: next.2)

def Table.run (t : Table) (x : ℕ) := t.runRefs x t.refs

theorem Table.runRefs_eq (t : Table) (x : ℕ)
    (rs : List (Fin t.tests.size × Fin t.evaluators.size)) :
    t.runRefs x rs = dispatch x (rs.map t.chart) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [runRefs, List.map_cons, dispatch, chart, ih]
    rfl

theorem Table.run_eq (t : Table) (x : ℕ) : t.run x = dispatch x t.expanded :=
  t.runRefs_eq x t.refs

def Table.storedWords (t : Table) : ℕ :=
  (t.tests.toList.map Test.words).sum + (t.evaluators.toList.map Evaluator.words).sum +
    2 * t.refs.length

end Incidence.AtlasDispatch
