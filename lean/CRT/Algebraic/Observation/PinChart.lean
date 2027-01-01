module

public import CRT.Algebraic.Observation.PinDesign
public import CRT.Execution.Atlases.Dispatch

/-!
# Paying for a query-dependent chart

Compile an address or a stored pair of coefficients to a real reader,
then run an actual first-hit scan. `hit` gives the estimate and its
work. The tariff counts query comparisons, acquisitions, multiplications
and additions, without charging for branching on a real value.
-/

@[expose] public section
noncomputable section
namespace Incidence.Dirichlet.Path
open AtlasDispatch

/-- A code word includes one or two addresses. Only the second form stores
coefficients and uses arithmetic at query time. -/
inductive Recipe
  | copy (i : ℕ)
  | blend (i j : ℕ) (u w : ℝ)

/-- Decoder with no access to the underlying field except through ask. -/
def Recipe.reader : Recipe → Reader ℕ
  | .copy i => direct i
  | .blend i j u w => .ask i fun x => .ask j fun y => .stop (u*x + w*y)

/-- The two precomputed weights give exactly the reader used in `two`. -/
theorem compiled (l r : ℕ) (a b : ℝ) :
    (Recipe.blend l r (b/(a+b)) (a/(a+b))).reader = mix l r a b := rfl

/-- Per-row arithmetic work after acquisition. -/
def Recipe.arithmetic : Recipe → ℕ
  | .copy _ => 0
  | .blend .. => 3

/-- The guard sees just the natural-number query. The evaluator receives
the field only through the recorded reader. -/
def chart (v : ℕ) (c : Recipe) : Chart (ℕ × (ℕ → ℝ)) ℝ where
  test z := decide (z.1 = v)
  eval z := (c.reader.run z.2).2
  testCharge := 1
  evalCharge := match c with | .copy _ => 1 | .blend .. => 5
  testStorage := 1
  evalStorage := match c with | .copy _ => 1 | .blend .. => 4

/-- Use one tested row per query. List order determines priority. -/
def table (f : ℕ → Recipe) (vs : List ℕ) := vs.map fun v => chart v (f v)

/-- Every hit implements its chart and pays for all prefix tests,
one successful test, actual acquisitions and decoder arithmetic. -/
theorem hit (f : ℕ → Recipe) (v : ℕ) (x : ℕ → ℝ) (pre post : List ℕ) (h : v ∉ pre) :
    let out := dispatch (v,x) (table f (pre ++ v :: post))
    out.1 = some ((f v).reader.run x).2 ∧
    cost out = pre.length + 1 + ((f v).reader.reads x).length + (f v).arithmetic := by
  have miss : ∀ c ∈ table f pre, c.test (v,x) = false := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    have ne : v ≠ i := fun e => h (e.symm ▸ hi)
    simp [chart, ne]
  have yes : (chart v (f v)).test (v,x) = true := by simp [chart]
  have work : ((table f pre).map Chart.testCharge).sum = pre.length := by
    simp [table, Function.comp_def, chart]
  have price := dispatch_hit_cost (v,x) _ _ (table f post) miss yes
  rw [work] at price
  have out := dispatch_hit (v,x) _ _ (table f post) miss yes
  simp only [table, List.map_append, List.map_cons] at out price ⊢
  constructor
  · rw [out]; rfl
  · rw [price]
    cases f v <;> simp [chart, Recipe.reader, Reader.reads, Reader.run, Recipe.arithmetic,
      direct, Nat.add_assoc]

end Incidence.Dirichlet.Path
