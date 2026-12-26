module

public import CRT.Representations.Feedback.OwnerStars

/-!
# Paying for list adjacency

Use filter_bound to charge the ordered-pair membership probes of the
raw bag filters. This ledger excludes endpoint comparisons and the
later tree message scans, which have separate bounds.
-/

@[expose] public section
namespace Incidence.Bags
open Join ChargedRunner
variable {I A B : Type}

/-- Instrument short-circuit universal testing with an additive cost. -/
def meter {X : Type} (f : X → Bool × ℕ) : List X → Bool × ℕ
  | [] => (true,0)
  | x::xs =>
    let a := f x
    if a.1 then
      let b := meter f xs
      (b.1,a.2+b.2)
    else (false,a.2)

/-- Uniform per-entry bounds also cover an early negative answer. -/
theorem meter_spec {X : Type} (f : X → Bool × ℕ) (g : X → Bool) (k : ℕ)
    (h : ∀ x, (f x).1 = g x ∧ (f x).2 ≤ k) (xs : List X) :
    (meter f xs).1 = xs.all g ∧ (meter f xs).2 ≤ xs.length*k := by
  induction xs with
  | nil => simp [meter]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := h x
    cases e : g x <;> simp [meter,a,e,ih.1,Nat.succ_mul] <;> omega

variable [DecidableEq I] (p : Problem I A) (es : List (I × I))

/-- Scan the stored edge list for each queried pair of bag positions. -/
def measured (is : List I) (x : I → A) :=
  meter (fun i => meter (fun j =>
    let a := probe (i,j) es
    (!a.1 || p.check i j (x i) (x j),a.2)) is) is

/-- The Boolean component is the existing local filter under the supplied
adjacency representation. The counter is for edge-list comparisons only. -/
theorem measured_spec (h : ∀ i j, p.active i j = (probe (i,j) es).1)
    (is : List I) (x : I → A) :
    (measured p es is x).1 = passes p is x ∧
    (measured p es is x).2 ≤ is.length * (is.length * es.length) := by
  unfold measured passes
  apply meter_spec
  intro i
  apply meter_spec
  intro j
  exact ⟨by simp [h],(probe_spec _ _).2⟩

variable [Inhabited A] (l : Layout I B)

/-- Accumulate the membership counter once for each generated tuple. -/
def filterCost : Shape B → ℕ
  | .tip b => ((tuples p (l.bag b)).map fun x => (measured p es (l.bag b) x).2).sum
  | .join a b => filterCost a + filterCost b

/-- Multiply the actual raw product count by the worst per-tuple scan
cost. Combine with all_products for a bound in width and domain size. -/
theorem filter_bound (h : ∀ i j, p.active i j = (probe (i,j) es).1)
    (k : ℕ) (w : ∀ b, (l.bag b).length ≤ k) (s : Shape B) :
    filterCost p es l s ≤ generatedCount p l s * (k * (k * es.length)) := by
  induction s with
  | join a b u v =>
    rw [filterCost,generatedCount,Nat.add_mul]
    exact Nat.add_le_add u v
  | tip b =>
    rw [filterCost,generatedCount]
    generalize tuples p (l.bag b) = xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add ih ((measured_spec p es h _ x).2.trans
        (Nat.mul_le_mul (w b) (Nat.mul_le_mul_right _ (w b))))

end Incidence.Bags
