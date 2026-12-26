module

public import CRT.Representations.Feedback.BagProduct

/-!
# Solving a cyclic constraint graph through a supplied tree

Local equality propagates along the actual attachment links. Read one
owner per variable to glue an executable result. The restriction and
billing identities transfer both branches of the tree solver.
-/

@[expose] public section
namespace Incidence.Bags
open Join
variable {I A B : Type} [DecidableEq B] (p : Problem I A) (l : Layout I B)

/-- Read each variable at its paying occurrence. -/
def glue (y : B → I → A) (i : I) := y (l.owner i) i

variable [DecidableEq I] [Inhabited A] [DecidableEq A]

/-- Execute the local reduction and retain the decoded function and price. -/
def minimise := (solve (input p l) l.shape).map fun z => (glue l z.pick,z.bill)

variable {p l} {w : ℕ}

private theorem agree {J : Set B} (t : Tables.Tree (fun b => {i | i ∈ l.bag b})
    (edge l.shape) J) (y : B → I → A) (h : legal (input p l) l.shape y) :
    ∀ b ∈ J, ∀ c ∈ J, ∀ i ∈ l.bag b, i ∈ l.bag c → y b i = y c i := by
  induction t with
  | root b =>
    intro a ha c hc i _ _
    rw [show a = b from ha,show c = b from hc]
  | @attach J b c _ old _ link run ih =>
    have step (a) (m : a ∈ J) (i) (u : i ∈ l.bag a) (z : i ∈ l.bag c) :
        y a i = y c i := by
      have k := run a m i u z
      rw [ih a m b old i u k]
      have e := h.2 b c link
      simp only [input,List.all_eq_true,decide_eq_true_eq] at e
      exact e i k z
    rintro a (rfl|ma) d (rfl|md) i u z
    · rfl
    · exact (step d md i z u).symm
    · exact step a ma i u z
    exact ih a ma d md i u z

variable (v : Valid p l w)
include v

/-- Every legal tree trace gives an original feasible assignment. -/
theorem glued (y : B → I → A) (h : legal (input p l) l.shape y) :
    Feasible p (glue l y) := by
  have row b := List.mem_filter.mp (h.1 b (v.all b))
  constructor
  · intro i
    exact entries p _ _ (row (l.owner i)).1 i (v.owns i)
  intro i j e
  obtain ⟨b,a,c⟩ := v.covers i j e
  have eq (k) (m : k ∈ l.bag b) : glue l y k = y b k :=
    agree v.running y h _ (Set.mem_univ _) b (Set.mem_univ _) k (v.owns k) m
  rw [eq i a,eq j c]
  exact (passes_iff p _ _).mp (row b).2 i a j c e

/-- Project any feasible competitor to a legal trace with its exact readback. -/
theorem restricted (x : I → A) (a : Feasible p x) :
    ∃ y, legal (input p l) l.shape y ∧ glue l y = x := by
  let y := fun b => restrictRow (l.bag b) x
  refine ⟨y,⟨?_,?_⟩,?_⟩
  · intro b _
    refine List.mem_filter.mpr ⟨generated p x a.1 _,(passes_iff p _ _).mpr ?_⟩
    intro i m j n e
    simpa [y,restrictRow,m,n] using a.2 i j e
  · intro b c _
    simp only [input,List.all_eq_true,decide_eq_true_eq]
    intro i m n
    simp [y,restrictRow,m,n]
  funext i
  simp [glue,y,restrictRow,v.owns]

variable [Fintype I]

/-- Double counting by the assigned owner. This holds even before
filtering, so changing a valid owner preserves any consistent bill. -/
theorem payment (y : B → I → A) :
    cost (input p l) l.shape y = bill p (glue l y) := by
  unfold cost bill
  simp only [input]
  calc
    _ = ∑ b ∈ nodes l.shape, ∑ i : I, if l.owner i = b then p.fee i (y b i) else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ m
      split
      · rename_i e
        exact (m (List.mem_toFinset.mpr (e ▸ v.owns i))).elim
      rfl
    _ = _ := by rw [Finset.sum_comm]; simp [v.all,glue]

/-- A successful computation returns a minimum original assignment. -/
theorem optimal {x : I → A} {n : ℕ} (e : minimise p l = some (x,n)) :
    Feasible p x ∧ n = bill p x ∧ ∀ z, Feasible p z → n ≤ bill p z := by
  obtain ⟨a,m,k⟩ := Option.map_eq_some_iff.mp e
  cases k
  obtain ⟨h,r,t⟩ := optimum _ _ v.unique m
  refine ⟨glued v _ h,r.trans (payment v _),?_⟩
  intro z hz
  obtain ⟨y,b,f⟩ := restricted v _ hz
  simpa only [payment v y,f] using t y b

omit [Fintype I] in
/-- Failure excludes exactly the assignments in the supplied domains. -/
theorem impossible : minimise p l = none ↔ ¬ ∃ x, Feasible p x := by
  rw [minimise,Option.map_eq_none_iff,failure _ _ v.unique]
  apply not_congr
  constructor
  · rintro ⟨y,h⟩
    exact ⟨_,glued v _ h⟩
  rintro ⟨x,h⟩
  obtain ⟨y,m,_⟩ := restricted v _ h
  exact ⟨_,m⟩

end Incidence.Bags
