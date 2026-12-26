module

public import CRT.Representations.Feedback.Prim
public import CRT.Representations.Feedback.RowRun

/-!
# Reading the two tree objectives
Compute scores from one base bank and the lengths of prepared domains.
Only the proof uses the relation enumeration. The executable fold visits
one boundary per join.
-/

@[expose] public section
namespace Incidence.Prim
open Join ChargedRunner
variable {I A T L O C : Type} [DecidableEq I] [Fintype I]

/-- Sum selected values directly on the traversal. -/
def tally (w : I × I → Value) : Shape I → Value
  | .tip _ => 0
  | .join l r => w (root l,root r) + (tally w l + tally w r)

/-- Distinct labels prevent repeated links in the traversal fold. -/
theorem tally_eq (w : I × I → Value) (s : Shape I) (h : distinct s) :
    tally w s = total w s := by
  induction s with
  | tip i =>
    have z : arcs (edge (.tip i)) = ∅ := by ext; simp [edge]
    simp [total,z,tally]
  | join l r a b =>
    have d := Finset.disjoint_left.mp h.2.2
    have eq : arcs (edge (.join l r)) =
        insert (root l,root r) (arcs (edge l) ∪ arcs (edge r)) := by
      ext ⟨x,y⟩
      simp [edge,or_comm]; tauto
    have n : (root l,root r) ∉ arcs (edge l) ∪ arcs (edge r) := by
      simp only [Finset.mem_union,mem_arcs]
      exact fun m => m.elim (fun e => d (ends l _ _ e).2 (inside r))
        (fun e => d (inside l) (ends r _ _ e).1)
    have u : Disjoint (arcs (edge l)) (arcs (edge r)) := by
      apply Finset.disjoint_left.mpr
      intro p x y
      exact d (ends l _ _ ((mem_arcs _ _).mp x)).1 (ends r _ _ ((mem_arcs _ _).mp y)).1
    rw [tally,a h.1,b h.2.1]
    unfold total
    rw [eq,Finset.sum_insert n,Finset.sum_union u]

variable [Fintype T] [DecidableEq T]

/-- Use the canonical finite state sum even with repeated reader enumerations. -/
def values (data : List (I × Finset T)) (d : Input I A) (p : I × I) : Value :=
  (∑ t : T, if p.1 ∈ fibre data t ∧ p.2 ∈ fibre data t then 1 else 0,
    (d.rows p.1).length * (d.rows p.2).length)

/-- Count the target from the same incidence data. -/
def goal (data : List (I × Finset T)) :=
  ∑ t : T, ((∑ i : I, if i ∈ fibre data t then 1 else 0) - 1 : ℕ)

omit [Fintype I] in
/-- Product penalties are independent of rooting. -/
theorem symmetric (data : List (I × Finset T)) (d : Input I A) (i j : I) :
    values data d (i,j) = values data d (j,i) := by
  simp [values,and_comm,mul_comm]

omit [Fintype I] in
/-- The secondary component is exactly the unpruned Join budget. -/
theorem second (data : List (I × Finset T)) (d : Input I A) (s : Shape I) :
    (tally (values data d) s).2 = budget d s := by
  induction s with
  | tip => rfl
  | join l r a b =>
    rw [tally,budget,Prod.snd_add,Prod.snd_add,a,b,add_comm]
    rfl

variable [Fintype L] [AddMonoid C] (Q : ChargedRunner T L O C) (r : I → T)
  (ids : List I) (all : ∀ i, i ∈ ids)

/-- The base preparation pass, retaining the saturation counter. -/
def regions := counted (fun i => (i,Q.reach (r i))) ids

include all
/-- Each state contributes once to the target. -/
theorem goal_eq : goal (regions Q r ids).1 = Weight.target Q r := by
  classical
  simp [goal,regions,counted_eq,fibre_mem Q r ids all,Weight.target,Weight.vertices,
    Weight.unitOf]

/-- Primary total on an arbitrary directed relation. -/
theorem first (d : Input I A) (e : I → I → Bool) :
    (∑ p ∈ arcs (fun i j => e i j = true), values (regions Q r ids).1 d p).1 =
      Weight.score Q r e := by
  classical
  unfold arcs
  rw [Finset.sum_filter,← Finset.univ_product_univ,Finset.sum_product]
  simp only [Prod.fst_sum,Weight.score]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : e i j = true <;>
    simp [h,regions,counted_eq,values,fibre_mem Q r ids all,Weight.unitOf]

end Incidence.Prim
