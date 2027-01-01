module

public import CRT.Execution.Observers.EventObserver
public import CRT.Complexity.SectionProfiles

/-!
# Charged first-hit selection

Give each chart a test and an evaluator. Read `dispatch_hit_cost` for
the exact price of a successful scan and `storage` for shared data.
-/

@[expose] public section

namespace Incidence.AtlasDispatch

open Set

/-- A test and its successful branch, with separate work and storage tariffs. -/
structure Chart (A B : Type) where
  test : A → Bool
  eval : A → B
  testCharge : ℕ
  evalCharge : ℕ
  testStorage : ℕ
  evalStorage : ℕ

/-- The dispatch trace records each Boolean result and the selected evaluator. -/
inductive Event where
  | tested (accepted : Bool) (charge : ℕ)
  | evaluated (charge : ℕ)
  deriving DecidableEq, Repr

/-- Work assigned to this recorded step. -/
def Event.charge : Event → ℕ
  | .tested _ k => k
  | .evaluated k => k

variable {A B : Type}

/-- Each test is evaluated once. Exactly one evaluator runs on success.
The recursion consumes one chart per failed test. -/
def dispatch (x : A) : List (Chart A B) → Option B × List Event
  | [] => (none, [])
  | c :: cs =>
    match c.test x with
    | true => (some (c.eval x), [.tested true c.testCharge, .evaluated c.evalCharge])
    | false =>
      let next := dispatch x cs
      (next.1, .tested false c.testCharge :: next.2)

/-- Sum recorded charges, including failed attempts. -/
def cost (run : Option B × List Event) : ℕ := (run.2.map Event.charge).sum

abbrev chargeObserver : Instrumentation.EventObserver Event :=
  ⟨ℕ, 0, fun s e => s + e.charge⟩

theorem fold_charge (events : List Event) (initial : ℕ) :
    events.foldl chargeObserver.observe initial = initial + (events.map Event.charge).sum := by
  induction events generalizing initial with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons]; rw [ih]
    change initial + e.charge + (es.map Event.charge).sum =
      initial + (e.charge + (es.map Event.charge).sum)
    exact Nat.add_assoc ..

theorem observe_charge (x : A) (cs : List (Chart A B)) :
    (dispatch x cs).2.foldl chargeObserver.observe chargeObserver.initial = cost (dispatch x cs) := by
  rw [fold_charge]
  exact Nat.zero_add _

/-- A supplied list implements the task only with certified test coverage,
domain soundness and correctness of each accepted evaluator. -/
structure Implements (cs : List (Chart A B)) (D : Set A) (f : A → B) : Prop where
  covers : ∀ x ∈ D, ∃ c ∈ cs, c.test x = true
  sound : ∀ c ∈ cs, ∀ x, c.test x = true → x ∈ D
  correct : ∀ c ∈ cs, ∀ x, c.test x = true → c.eval x = f x

theorem dispatch_correct_of_accepts (x : A) (cs : List (Chart A B)) (f : A → B)
    (hs : ∃ c ∈ cs, c.test x = true)
    (hc : ∀ c ∈ cs, c.test x = true → c.eval x = f x) :
    (dispatch x cs).1 = some (f x) := by
  induction cs with
  | nil => simp at hs
  | cons c cs ih =>
    cases h : c.test x with
    | true => simp [dispatch, h, hc c (List.mem_cons_self ..) h]
    | false =>
      have htail : ∃ c ∈ cs, c.test x = true := by
        obtain ⟨d, hd, ht⟩ := hs
        rcases List.mem_cons.mp hd with rfl | hm
        · simp [h] at ht
        · exact ⟨d, hm, ht⟩
      simpa [dispatch, h] using ih htail (fun d hd => hc d (List.mem_cons_of_mem _ hd))

theorem dispatch_none_iff (x : A) (cs : List (Chart A B)) :
    (dispatch x cs).1 = none ↔ ∀ c ∈ cs, c.test x = false := by
  induction cs with
  | nil => simp [dispatch]
  | cons c cs ih => cases h : c.test x <;> simp [dispatch, h, ih]

theorem Implements.total {cs : List (Chart A B)} {D : Set A} {f : A → B}
    (h : Implements cs D f) (x : D) : (dispatch x.val cs).1 = some (f x.val) :=
  dispatch_correct_of_accepts x.val cs f (h.covers x.val x.property)
    (fun c hc => h.correct c hc x.val)

theorem Implements.outside {cs : List (Chart A B)} {D : Set A} {f : A → B}
    (h : Implements cs D f) {x : A} (hx : x ∉ D) : (dispatch x cs).1 = none := by
  apply (dispatch_none_iff ..).mpr
  intro c hc
  cases he : c.test x
  · rfl
  · exact (hx (h.sound c hc x he)).elim

theorem Implements.same_output {cs ds : List (Chart A B)} {D : Set A} {f : A → B}
    (h : Implements cs D f) (g : Implements ds D f) (x : A) :
    (dispatch x cs).1 = (dispatch x ds).1 := by
  by_cases hx : x ∈ D
  · exact (h.total ⟨x,hx⟩).trans (g.total ⟨x,hx⟩).symm
  · rw [h.outside hx, g.outside hx]

theorem Implements.perm {cs ds : List (Chart A B)} {D : Set A} {f : A → B}
    (h : Implements cs D f) (p : cs.Perm ds) : Implements ds D f := by
  refine ⟨fun x hx => ?_,fun c hc => h.sound c (p.mem_iff.mpr hc),
    fun c hc => h.correct c (p.mem_iff.mpr hc)⟩
  obtain ⟨c, hc, ht⟩ := h.covers x hx
  exact ⟨c,p.mem_iff.mp hc,ht⟩

/-- A concrete refinement may use different tests and charges. Each new
accepted evaluator must inherit a matching old evaluator, and every old hit
must be covered by the new tests. -/
theorem Implements.refine {cs ds : List (Chart A B)} {D : Set A} {f : A → B}
    (h : Implements cs D f)
    (cover : ∀ c ∈ cs, ∀ x, c.test x = true → ∃ d ∈ ds, d.test x = true)
    (inherit_eval : ∀ d ∈ ds, ∀ x, d.test x = true →
      ∃ c ∈ cs, c.test x = true ∧ d.eval x = c.eval x) :
    Implements ds D f := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, hc, ht⟩ := h.covers x hx
    exact cover c hc x ht
  · intro d hd x ht
    obtain ⟨c, hc, hcTest, _⟩ := inherit_eval d hd x ht
    exact h.sound c hc x hcTest
  · intro d hd x ht
    obtain ⟨c, hc, hcTest, he⟩ := inherit_eval d hd x ht
    exact he.trans (h.correct c hc x hcTest)

/-- Exact tested-prefix accounting and evaluator charge. -/
theorem dispatch_hit (x : A) (pre : List (Chart A B)) (hit : Chart A B)
    (suffix : List (Chart A B)) (h : ∀ c ∈ pre, c.test x = false)
    (hh : hit.test x = true) :
    dispatch x (pre ++ hit :: suffix) =
      (some (hit.eval x), pre.map (fun c => .tested false c.testCharge) ++
        [.tested true hit.testCharge, .evaluated hit.evalCharge]) := by
  induction pre with
  | nil => simp [dispatch, hh]
  | cons c cs ih =>
    simp [dispatch, h c (List.mem_cons_self ..), ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]

/-- Every earlier test contributes, even if all charts give equal answers. -/
theorem dispatch_hit_cost (x : A) (pre : List (Chart A B)) (hit : Chart A B)
    (suffix : List (Chart A B)) (h : ∀ c ∈ pre, c.test x = false)
    (hh : hit.test x = true) :
    cost (dispatch x (pre ++ hit :: suffix)) =
      (pre.map Chart.testCharge).sum + hit.testCharge + hit.evalCharge := by
  rw [dispatch_hit x pre hit suffix h hh]
  simp [cost, List.map_map, Function.comp_def, Event.charge, Nat.add_assoc]

/-- A uniform upper bound on actual execution charge, allowing any
pattern of test outcomes. -/
def worstCharge : List (Chart A B) → ℕ
  | [] => 0
  | c :: cs => c.testCharge + max c.evalCharge (worstCharge cs)

theorem cost_le_worstCharge (x : A) (cs : List (Chart A B)) :
    cost (dispatch x cs) ≤ worstCharge cs := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    cases h : c.test x with
    | true =>
      simp only [dispatch, h, cost, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Event.charge, Nat.add_zero, worstCharge]
      exact Nat.add_le_add_left (le_max_left ..) _
    | false =>
      simp only [dispatch, h, cost, List.map_cons, List.sum_cons, Event.charge, worstCharge]
      exact Nat.add_le_add_left (ih.trans (le_max_right ..)) _

theorem event_count_le (x : A) (cs : List (Chart A B)) :
    (dispatch x cs).2.length ≤ cs.length + 1 := by
  induction cs with
  | nil => simp [dispatch]
  | cons c cs ih => cases h : c.test x <;> simp [dispatch, h]; omega

/-- Counts of exclusive test and evaluation data, selector and shared data. -/
structure Storage where
  tests : ℕ
  evaluators : ℕ
  selector : ℕ
  shared : ℕ

/-- The supplied selector and shared-table entries are separate charges.
The per-chart entries must be exclusive of the supplied shared charge. -/
def storage (selector shared : ℕ) (cs : List (Chart A B)) : Storage :=
  ⟨(cs.map Chart.testStorage).sum, (cs.map Chart.evalStorage).sum, selector, shared⟩

/-- A dispatcher is one presentation in an enriched class. The class charges
the worst source bound, while implementation certificates also control misses. -/
def dispatcherClass (A B : Type) : WitnessClass A B where
  Template := List (Chart A B)
  cost := worstCharge
  realizes cs D f := ∀ x ∈ D, (dispatch x cs).1 = some (f x)
  restrict h hr := fun x hx => hr x (h hx)
  congr he hr := fun x hx => (hr x hx).trans (congrArg some (he hx))

theorem Implements.within {cs : List (Chart A B)} {D : Set A} {f : A → B}
    (h : Implements cs D f) : (dispatcherClass A B).Within D f (worstCharge cs) :=
  ⟨cs, fun x hx => h.total ⟨x, hx⟩, le_rfl⟩

end Incidence.AtlasDispatch
