module

public import CRT.Representations.Feedback.AutoSection

/-!
# Work before and after tree discovery

Use discovery for the measured preparation and proposal counts.
The incidence allowance expands each proposal by its entire label-state
rectangle. Scans counts actual Boolean calls to the concrete solver.
-/

@[expose] public section
namespace Incidence.ChargedRunner
open Join
variable {I S T L O C : Type} [DecidableEq I]

/-- A distinct binary traversal has one fewer link than labels. -/
theorem link_count (s : Shape I) (u : distinct s) :
    Bags.links s + 1 = (nodes s).card := by
  induction s with
  | tip => simp [Bags.links,nodes]
  | join l r a b =>
    rw [Bags.links,nodes,Finset.card_union_of_disjoint u.2.2,← a u.1,← b u.2.1]
    omega

omit [DecidableEq I] in
private theorem limit {A : Type} (d : Input I A) (k : ℕ)
    (h : ∀ i, (d.rows i).length ≤ k) (s : Shape I) :
    budget d s ≤ Bags.links s * (k*k) := by
  induction s with
  | tip => simp [budget,Bags.links]
  | join l r a b =>
    rw [budget,Bags.links,Nat.succ_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add a b) (Nat.mul_le_mul (h _) (h _))

variable [Fintype T] [DecidableEq T] [Fintype L] [AddMonoid C]
  {Q : ChargedRunner T L O C} {ids : List I} {ts : List T}

/-- Three incidence reads per potential blocker, allowing the full
rectangle on every measured probe, even on skipped diagonal entries. -/
theorem incidenceBudget (r : I → T) (nd : ids.Nodup)
    (all : ∀ i, i ∈ ids) (full : ∀ t, t ∈ ts) :
    (Q.discover r ids ts).2.2 * (3 * ids.length * ts.length) ≤
      3 * ids.length ^ 4 * ts.length := by
  have c := (Q.discovery r ids ts nd all full).2.2
  refine (Nat.mul_le_mul_right _ c).trans ?_
  simp only [pow_succ,pow_zero,one_mul]
  exact le_of_eq (by ac_rfl)

variable [Fintype S] [DecidableEq S] {P : ChargedRunner S L O C}
  {M : Market I S T}

/-- After discovery, at most d squared pair tests per link in aggregate.
The root solver needs no further bag products. -/
theorem purchaseScans (a : Ready P Q M ids ts) {s : Shape I}
    (e : Q.traversal M.roots ids ts = some s) (d : ℕ)
    (h : ∀ i, (M.candidates i).length ≤ d) :
    (run (P.table M) s).2 ≤ (ids.length - 1) * (d*d) := by
  have v := readyTree a e
  have eq : nodes s = ids.toFinset := by
    ext i; simp [v.allNodes,a.base.listed]
  have c := link_count s v.unique
  rw [eq,List.toFinset_card_of_nodup a.once] at c
  rw [show ids.length - 1 = Bags.links s by omega]
  exact (work _ _).2.trans (limit _ d (fun i => (List.length_filter_le _ _).trans (h i)) s)

end Incidence.ChargedRunner
