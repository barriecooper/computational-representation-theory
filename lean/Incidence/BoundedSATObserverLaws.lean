module

public import Incidence.BoundedSAT

public section

namespace Incidence.BoundedSAT

open Incidence.Instrumentation
open Tree Tree.ObserverKernel

variable {n : Nat} {a b : EventObserver Event}
variable {rel : a.State → b.State → Prop}
variable (update : ∀ {s t}, ∀ e, rel s t → rel (a.observe s e) (b.observe t e))

section
include update

private theorem clause_simulate (x : Assignment n) (c : Std.Sat.CNF.Clause (Fin n))
    {s t} (h : rel s t) :
    ObservationsAgree rel (clauseWith a x c s) (clauseWith b x c t) := by
  unfold clauseWith
  exact scanWith_simulate _ _ _ rel (fun _ _ _ h => ⟨rfl, update .literal h⟩)
    _ _ _ (update (.clause c.literals.isEmpty) h)

private theorem local_simulate (cs : List (Std.Sat.CNF.Clause (Fin n))) (x : Assignment n)
    {s t} (h : rel s t) :
    ObservationsAgree rel (localWith a cs x s) (localWith b cs x t) :=
  scanWith_simulate _ _ _ rel (fun c _ _ h => clause_simulate update x c h) _ _ _ h

private theorem pair_simulate (keys : Bag n) (x y : Assignment n) {s t} (h : rel s t) :
    ObservationsAgree rel (pairWith a keys x y s) (pairWith b keys x y t) :=
  scanWith_simulate _ _ _ rel (fun _ _ _ h => ⟨rfl, update .bit h⟩) _ _ _ (update .pair h)

private theorem join_simulate (keys : Bag n) (child : List (Assignment n))
    (x : Assignment n) {s t} (h : rel s t) :
    ObservationsAgree rel (joinWith a keys child x s) (joinWith b keys child x t) :=
  scanWith_simulate _ _ _ rel (fun y _ _ h => pair_simulate update keys x y h) _ _ _ h

private theorem fork_simulate (cs : List (Std.Sat.CNF.Clause (Fin n)))
    (lb rb : Bag n) (lt rt : List (Assignment n)) (x : Assignment n) {s t} (h : rel s t) :
    ObservationsAgree rel (forkWith a cs lb rb lt rt x s) (forkWith b cs lb rb lt rt x t) := by
  unfold forkWith
  refine scanWith_cons_simulate _ _ _ rel _ _ _ _ _ _ (local_simulate update cs x h) ?_
  intro u v huv
  refine scanWith_cons_simulate _ _ _ rel _ _ _ _ _ _ (join_simulate update lb lt x huv) ?_
  intro u v huv
  exact scanWith_cons_simulate _ _ _ rel _ _ _ _ _ _ (join_simulate update rb rt x huv)
    (fun _ _ h => ⟨rfl, h⟩)

theorem tableWith_simulate (tree : Tree n) {s t} (h : rel s t) :
    ObservationsAgree rel (tableWith a tree s) (tableWith b tree t) := by
  induction tree generalizing s t with
  | leaf bag cs =>
    exact filterWith_simulate _ _ rel (fun x _ _ h => local_simulate update cs x
      (update .candidate h)) _ _ _ h
  | fork bag cs left right ihl ihr =>
    have hl := ihl h
    have hr := ihr hl.2
    unfold tableWith
    simp only
    rw [hl.1, hr.1]
    exact filterWith_simulate _ _ rel (fun x _ _ h => fork_simulate update cs _ _ _ _ x
      (update .candidate h)) _ _ _ hr.2

end

theorem tableWith_transport (f : EventObserver.Hom a b) (tree : Tree n) (s : a.State) :
    let result := tableWith a tree s
    (result.1, f.map result.2) = tableWith b tree (f.map s) := by
  have h := tableWith_simulate (rel := fun x y => f.map x = y)
    (fun e h => (f.update _ e).trans (congrArg (fun x => b.observe x e) h)) tree (s := s) (t := f.map s) rfl
  exact Prod.ext h.1 h.2

theorem tableWith_product (a b : EventObserver Event) (tree : Tree n)
    (s : a.State) (t : b.State) :
    tableWith (a.product b) tree (s, t) =
      ((tableWith a tree s).1, (tableWith a tree s).2, (tableWith b tree t).2) := by
  have hl := tableWith_transport (a.productLeft b) tree (s, t)
  have hr := tableWith_transport (a.productRight b) tree (s, t)
  exact Prod.ext (congrArg (Prod.fst : List (Assignment n) × a.State → _) hl)
    (Prod.ext (congrArg (Prod.snd : List (Assignment n) × a.State → _) hl)
      (congrArg (Prod.snd : List (Assignment n) × b.State → _) hr))

theorem tableWith_replay (o : EventObserver Event) (tree : Tree n) (state : o.State) :
    (tableWith o tree state).2 =
      (tableWith (EventObserver.trace Event) tree []).2.reverse.foldl o.observe state :=
  (tableWith_simulate (a := EventObserver.trace Event) (b := o) (rel := fun es x => es.reverse.foldl o.observe state = x)
    (fun e h => (o.replay_update state _ e).trans (congrArg (fun x => o.observe x e) h))
    tree (s := []) (t := state) rfl).2.symm

theorem Tree.runWithObserver_product (tree : Tree n) (a b : EventObserver Event) :
    tree.runWithObserver (a.product b) =
      ((tree.runWithObserver a).1, (tree.runWithObserver a).2, (tree.runWithObserver b).2) :=
  tableWith_product a b tree a.initial b.initial

theorem Tree.runWithObserver_replay (tree : Tree n) (o : EventObserver Event) :
    (tree.runWithObserver o).2 =
      (tree.runWithObserver (EventObserver.trace Event)).2.reverse.foldl o.observe o.initial :=
  tableWith_replay o tree o.initial

theorem Tree.runWithObserver_project (tree : Tree n) (o : EventObserver E)
    (p : Event → Option E) :
    (tree.runWithObserver (o.project p)).2 =
      ((tree.runWithObserver (EventObserver.trace Event)).2.reverse.filterMap p).foldl
        o.observe o.initial := by
  rw [tree.runWithObserver_replay, EventObserver.fold_project]

end Incidence.BoundedSAT
