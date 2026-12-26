module

public import CRT.Representations.Feedback.TreeSolve
public import Mathlib.Data.List.Dedup

/-!
# Separator messages
Share the winning child across equal parent keys. The counter charges
child tests, separately from key extraction, deduplication and lookup.

Use indexed when the parent side of each test factors through a separator key. Apply
saving with that factorization to reuse the baseline correctness results and compare
the child-test counts.
-/

@[expose] public section
namespace Incidence.Join
open Shape
variable {I A K : Type} [DecidableEq I] [DecidableEq K]

/-- Read the first cached minimum for a parent key. A missing entry and an entry with
no support both yield none. The traversal populates every queried key. -/
def fetch (k : K) : List (K × Option (P I A)) → Option (P I A)
  | [] => none
  | (j,x)::xs => if k = j then x else fetch k xs

omit [DecidableEq I] in
/-- Materialising a function on a list of keys preserves its answer for each listed
key, including a cached failure. -/
theorem cached (f : K → Option (P I A)) (k : K) (ks : List K) (h : k ∈ ks) :
    fetch k (ks.map fun j => (j,f j)) = f k := by
  induction ks with
  | nil => simp at h
  | cons j ks ih =>
    by_cases e : k = j
    · simp [e,fetch]
    · simp [fetch,e,ih ((List.mem_cons.mp h).resolve_left e)]

variable (d : Input I A) (key : I → I → A → K) (test : I → I → K → A → Bool)

/-- Build one child minimum per distinct surviving parent key and reuse it in parent
order. Equivalence needs the factorization in saving. The counter excludes key
generation, deduplication and lookup. -/
def indexed : Shape I → List (P I A) × ℕ
  | tip i => run d (tip i)
  | join l r =>
    let (xs,m) := indexed l
    let (ys,n) := indexed r
    let tag := fun x : P I A => key (root l) (root r) (x.pick (root l))
    let ks := (xs.map tag).dedup
    let cache := ks.map fun k => (k,best (ys.filter fun y =>
      test (root l) (root r) k (y.pick (root r))))
    (xs.filterMap (fun x => (fetch (tag x) cache).map (merge r x)),
      m+n+ks.length*ys.length)

/-- If each directed test depends on the parent only through its key, indexing
preserves the entire ordered trace list, including ties, and uses no more child
tests. Key processing costs can still outweigh those savings. -/
theorem saving (factor : ∀ i j a b, test i j (key i j a) b = d.test i j a b)
    (s : Shape I) :
    (indexed d key test s).1 = (run d s).1 ∧
    (indexed d key test s).2 ≤ (run d s).2 := by
  induction s with
  | tip => exact ⟨rfl,le_rfl⟩
  | join l r a b =>
    simp only [indexed,run,a.1,b.1]
    constructor
    · apply List.filterMap_congr
      intro x m
      rw [cached]
      · simp only [factor,choices]
      · exact List.mem_dedup.mpr (List.mem_map.mpr ⟨x,m,rfl⟩)
    · refine Nat.add_le_add (Nat.add_le_add a.2 b.2) (Nat.mul_le_mul_right _ ?_)
      exact (List.dedup_sublist _).length_le.trans (by simp)

end Incidence.Join
