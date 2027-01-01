module

public import CRT.Algebraic.Observation.HeatAccuracy

/-!
# Dispatching the heat stencil

A plan changes the count, never the supplied mesh. Start at `receipt`
for an individual run. `invoice` combines the paid scans with one
construction and one residence charge for each stored cell.
-/

@[expose] public section
noncomputable section
namespace Incidence.HeatAtlas
open AtlasDispatch

/-- Test on one of the two supplied mesh coefficients. -/
def quick (m : Mesh) : Bool := decide (m.x ≤ 1/5)

/-- A single schedule or a comparison and fallback. In a split plan,
the two counts are always listed in easy, hard order. -/
inductive Plan where
  | common (k : ℕ)
  | split (easyFirst : Bool) (easy hard : ℕ)

/-- Selected steps per half. -/
def Plan.count : Plan → Bool → ℕ
  | .common k, _ => k
  | .split _ e h, b => if b then e else h

/-- Work for reading two rates and two values, assembly, the two loops,
interface mean and three reported values. -/
def work (k : ℕ) := 4 + 9 + k*6 + 2 + k + 3

/-- Unconditional chart including one test and one private count cell. -/
def fallback (k : ℕ) : Chart (Mesh × ℝ × ℝ) ((ℝ × ℝ) × ℝ) :=
  ⟨fun _ => true, fun r => solve r.1 k r.2, 1, work k, 0, 1⟩

/-- One comparison and branch. The cutoff and orientation are stored. -/
def guardChart (b : Bool) (k : ℕ) : Chart (Mesh × ℝ × ℝ) ((ℝ × ℝ) × ℝ) :=
  ⟨fun r => quick r.1 == b, fun r => solve r.1 k r.2, 2, work k, 2, 1⟩

/-- The table shares the stencil and all working registers. -/
def Plan.table : Plan → List (Chart (Mesh × ℝ × ℝ) ((ℝ × ℝ) × ℝ))
  | .common k => [fallback k]
  | .split b e h => [guardChart b (if b then e else h), fallback (if b then h else e)]

/-- Selector events on the given mesh class, including the failed prefix. -/
def Plan.scan : Plan → Bool → List Event
  | .common _, _ => [.tested true 1]
  | .split first _ _, b =>
    if b = first then [.tested true 2] else [.tested false 2, .tested true 1]

/-- Exact report and trace. The evaluator is the two-loop evolution. -/
theorem receipt (p : Plan) (m : Mesh) (z : ℝ × ℝ) :
    dispatch (m,z) p.table =
      (some (solve m (p.count (quick m)) z),
       p.scan (quick m) ++ [.evaluated (work (p.count (quick m)))]) := by
  cases p with
  | common => rfl
  | split first e h =>
    cases first <;> cases hx : quick m <;>
      simp [Plan.table, Plan.count, Plan.scan, dispatch, guardChart, fallback, hx]

/-- A plan guarantees the tolerance uniformly, even for unobserved future
jobs in either class. -/
def Plan.valid (p : Plan) := ∀ m : Mesh, meets m (p.count (quick m)) tolerance

/-- Accuracy for the output of the actual first-hit evaluator. -/
theorem delivered {p : Plan} (hp : p.valid) (m : Mesh) (u v : ℝ)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    ∃ r, (dispatch (m,nodes u v) p.table).1 = some r ∧
      close tolerance r (full m 2 (nodes u v)) := by
  rw [receipt]
  exact ⟨_, rfl, (hp m).2 u v hu hv⟩

/-- Ten common cells, with one installation and one residence tariff.
Only genuinely private chart data are added. -/
def Plan.setup (p : Plan) : ℕ :=
  let s := storage 0 10 p.table
  2 * (s.shared + s.selector + s.tests + s.evaluators)

/-- Job price on a given mesh class. -/
def Plan.price (p : Plan) (b : Bool) :=
  ((p.scan b).map Event.charge).sum + work (p.count b)

/-- The class price is the recorded dispatch cost on every input in it. -/
theorem charge (p : Plan) (m : Mesh) (z : ℝ × ℝ) :
    cost (dispatch (m,z) p.table) = p.price (quick m) := by
  rw [receipt]
  simp [Plan.price, cost, Event.charge]

/-- Price of a batch with prescribed easy and hard multiplicities. -/
def invoice (e h : ℕ) (p : Plan) :=
  p.setup + e * p.price true + h * p.price false

/-- Closed cost of a common count, including the successful test. -/
theorem common_price (e h k : ℕ) :
    invoice e h (.common k) = 22 + e * (19+7*k) + h * (19+7*k) := by
  simp [invoice, Plan.price, Plan.scan, Plan.setup, storage, Plan.table,
    Plan.count, fallback, Event.charge, work]
  ring

/-- Only jobs reaching the fallback pay its test. -/
theorem split_price (e h i j : ℕ) (b : Bool) :
    invoice e h (.split b i j) =
      28 + e * (20+7*i) + h * (20+7*j) + (if b then h else e) := by
  cases b <;> simp [invoice, Plan.price, Plan.scan, Plan.setup, storage, Plan.table,
    Plan.count, fallback, guardChart, Event.charge, work] <;> ring

end Incidence.HeatAtlas
