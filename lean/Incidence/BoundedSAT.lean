module

public import Std.Sat.CNF.Sat
public import Incidence.Sections
public import Incidence.EventObserver

@[expose] public section

namespace Incidence.BoundedSAT

open Std.Sat Incidence.Instrumentation

abbrev Assignment (n : Nat) := Fin n → Bool
abbrev Bag (n : Nat) := List (Fin n)

/-- Clause lists are stored at their owners. Unary nodes can use an empty dummy leaf. -/
inductive Tree (n : Nat)
  | leaf (bag : Bag n) (localClauses : List (CNF.Clause (Fin n)))
  | fork (bag : Bag n) (localClauses : List (CNF.Clause (Fin n))) (left right : Tree n)

theorem clause_eval_literals {V : Type*} (x : V → Bool) (c : CNF.Clause V) :
    c.eval x = c.literals.any (fun (i, p) => x i == p) := by
  induction c using CNF.Clause.inductionOn with
  | empty => simp
  | add c i p ih => simp [CNF.Clause.literals_add, ih, Bool.or_comm]

namespace Tree

def bag : Tree n → Bag n
  | .leaf b _ | .fork b _ _ _ => b

def vars : Tree n → Bag n
  | .leaf b _ => b
  | .fork b _ l r => b ++ l.vars ++ r.vars

def clauses : Tree n → List (CNF.Clause (Fin n))
  | .leaf _ cs => cs
  | .fork _ cs l r => cs ++ l.clauses ++ r.clauses

def width : Tree n → Nat
  | .leaf b _ => b.length
  | .fork b _ l r => max b.length (max l.width r.width)

def Owned (b : Bag n) (cs : List (CNF.Clause (Fin n))) : Prop :=
  ∀ c ∈ cs, ∀ v, CNF.Clause.VarMem v c → v ∈ b

/-- Edge cuts of the running-intersection condition, stated at each fork. -/
def Valid : Tree n → Prop
  | .leaf b cs => b.Nodup ∧ Owned b cs
  | .fork b cs l r => b.Nodup ∧ Owned b cs ∧ l.Valid ∧ r.Valid ∧
    (∀ v ∈ b, v ∈ l.vars → v ∈ l.bag) ∧
    (∀ v ∈ b, v ∈ r.vars → v ∈ r.bag) ∧
    (∀ v ∈ l.vars, v ∈ r.vars → v ∈ b)

theorem bag_subset_vars (t : Tree n) : t.bag ⊆ t.vars := by
  intro v hv
  cases t with
  | leaf => exact hv
  | fork => exact List.mem_append_left _ (List.mem_append_left _ hv)

theorem owned (t : Tree n) (h : t.Valid) : Owned t.vars t.clauses := by
  induction t with
  | leaf b cs => exact h.2
  | fork b cs l r ihl ihr =>
    obtain ⟨_, hb, hl, hr, _⟩ := h
    intro c hc v hv
    simp only [clauses, List.mem_append] at hc
    simp only [vars, List.mem_append]
    rcases hc with (hc | hc) | hc
    · exact Or.inl (Or.inl (hb c hc v hv))
    · exact Or.inl (Or.inr (ihl hl c hc v hv))
    · exact Or.inr (ihr hr c hc v hv)

def Holds (cs : List (CNF.Clause (Fin n))) (x : Assignment n) : Prop :=
  ∀ c ∈ cs, c.eval x = true

def Agree (b : Bag n) (x y : Assignment n) : Prop :=
  ∀ v ∈ b, x v = y v

theorem holds_of_agree {b : Bag n} {cs : List (CNF.Clause (Fin n))}
    (h : Owned b cs) {x y : Assignment n} (he : Agree b x y) (hx : Holds cs x) :
    Holds cs y := by
  intro c hc
  rw [← CNF.Clause.eval_congr x y c (fun v hv => he v (h c hc v hv))]
  exact hx c hc

def Extends (t : Tree n) (x : Assignment n) : Prop :=
  ∃ y, Agree t.bag x y ∧ Holds t.clauses y

def shared (b c : Bag n) : Bag n := b.filter c.contains

theorem mem_shared {b c : Bag n} {v : Fin n} : v ∈ shared b c ↔ v ∈ b ∧ v ∈ c := by
  simp [shared]

theorem extends_leaf (b : Bag n) (cs : List (CNF.Clause (Fin n))) (h : Owned b cs)
    (x : Assignment n) : (.leaf b cs : Tree n).Extends x ↔ Holds cs x :=
  ⟨fun ⟨_, he, hy⟩ => holds_of_agree h (fun v hv => (he v hv).symm) hy,
   fun hx => ⟨x, fun _ _ => rfl, hx⟩⟩

theorem extends_fork (b : Bag n) (cs : List (CNF.Clause (Fin n))) (l r : Tree n)
    (h : (.fork b cs l r : Tree n).Valid) (x : Assignment n) :
    (.fork b cs l r : Tree n).Extends x ↔ Holds cs x ∧
      (∃ y, Agree (shared b l.bag) x y ∧ l.Extends y) ∧
      (∃ z, Agree (shared b r.bag) x z ∧ r.Extends z) := by
  obtain ⟨_, hb, hl, hr, hbl, hbr, hlr⟩ := h
  constructor
  · rintro ⟨y, he, hy⟩
    refine ⟨holds_of_agree hb (fun v hv => (he v hv).symm) ?_,
      ⟨y, fun v hv => he v (mem_shared.mp hv).1, y, fun _ _ => rfl, ?_⟩,
      ⟨y, fun v hv => he v (mem_shared.mp hv).1, y, fun _ _ => rfl, ?_⟩⟩
    · intro c hc
      exact hy c (by simp [clauses, hc])
    · intro c hc
      exact hy c (by simp [clauses, hc])
    · intro c hc
      exact hy c (by simp [clauses, hc])
  · rintro ⟨hx, ⟨yl, hxy, y, hyl, hy⟩, ⟨zr, hxz, z, hzr, hz⟩⟩
    let w (v : Fin n) := if v ∈ b then x v else if v ∈ l.vars then y v else z v
    have hw : Agree b x w := fun v hv => by simp [w, hv]
    have hwleft : Agree l.vars y w := by
      intro v hv
      by_cases hvb : v ∈ b
      · have hvl := hbl v hvb hv
        simpa [w, hvb] using ((hxy v (mem_shared.mpr ⟨hvb, hvl⟩)).trans (hyl v hvl)).symm
      · simp [w, hvb, hv]
    have hwright : Agree r.vars z w := by
      intro v hv
      by_cases hvb : v ∈ b
      · have hvr := hbr v hvb hv
        simpa [w, hvb] using ((hxz v (mem_shared.mpr ⟨hvb, hvr⟩)).trans (hzr v hvr)).symm
      · have hnv : v ∉ l.vars := fun hv' => hvb (hlr v hv' hv)
        simp [w, hvb, hnv]
    refine ⟨w, hw, ?_⟩
    intro c hc
    simp only [clauses, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact holds_of_agree hb hw hx c hc
    · exact holds_of_agree (l.owned hl) hwleft hy c hc
    · exact holds_of_agree (r.owned hr) hwright hz c hc

/-- The child boundary map observes the two restricted rows independently. -/
def childSpan (b : Bag n) (l r : Tree n) :
    BoundarySpan
      (({v // v ∈ shared b l.bag} → Bool) × ({v // v ∈ shared b r.bag} → Bool)) Unit where
  State := {y // l.Extends y} × {z // r.Extends z}
  input p := (fun v => p.1.val v.val, fun v => p.2.val v.val)
  output _ := ()

def parentRestriction (b : Bag n) (l r : Tree n) (x : Assignment n) :
    ({v // v ∈ shared b l.bag} → Bool) × ({v // v ∈ shared b r.bag} → Bool) :=
  (fun v => x v.val, fun v => x v.val)

/-- The join witnesses are exactly the states of the existing boundary pullback
over the parent row, with its local check imposed separately. -/
theorem extends_fork_pullback (b : Bag n) (cs : List (CNF.Clause (Fin n))) (l r : Tree n)
    (h : (.fork b cs l r : Tree n).Valid) (x : Assignment n) :
    (.fork b cs l r : Tree n).Extends x ↔ Holds cs x ∧
      Nonempty ({q : ((childSpan b l r).pullback (parentRestriction b l r)).State //
        ((childSpan b l r).pullback (parentRestriction b l r)).input q = x}) := by
  rw [extends_fork b cs l r h]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨y, hy, hey⟩, ⟨z, hz, hez⟩⟩
    refine ⟨⟨⟨(x, ⟨⟨y, hey⟩, ⟨z, hez⟩⟩), ?_⟩, rfl⟩⟩
    exact Prod.ext (funext fun v => (hy v.val v.property).symm)
      (funext fun v => (hz v.val v.property).symm)
  · rintro ⟨⟨⟨⟨a, ⟨⟨y, hey⟩, ⟨z, hez⟩⟩⟩, he⟩, ha⟩⟩
    change a = x at ha
    subst a
    exact ⟨⟨y, fun v hv => (congrFun (congrArg Prod.fst he) ⟨v, hv⟩).symm, hey⟩,
      ⟨z, fun v hv => (congrFun (congrArg Prod.snd he) ⟨v, hv⟩).symm, hez⟩⟩

/-- Branch only on bag variables. Every assignment stores a vector indexed by
the instance's variable indices, which are also the precomputed join positions. -/
def rowVectors (n : Nat) : Bag n → List (Vector Bool n)
  | [] => [Vector.replicate n false]
  | v :: vs => (rowVectors n vs).flatMap fun x =>
      [x.set v.val false v.isLt, x.set v.val true v.isLt]

def rows (b : Bag n) : List (Assignment n) := (rowVectors n b).map Vector.get

theorem rows_nil : rows ([] : Bag n) = [fun _ => false] := by
  simp only [rows, rowVectors, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  funext u
  change (Vector.replicate n false)[u.val] = false
  simp

theorem rows_cons (v : Fin n) (vs : Bag n) :
    rows (v :: vs) = (rows vs).flatMap fun x =>
      [fun u => if u == v then false else x u, fun u => if u == v then true else x u] := by
  simp only [rows, rowVectors, List.map_flatMap, List.flatMap_map]
  congr 1
  funext x
  have getSet (b : Bool) : (x.set v.val b v.isLt).get =
      fun u => if u == v then b else x.get u := by
    funext u
    change (x.set v.val b v.isLt)[u.val] = (if u == v then b else x[u.val])
    by_cases h : u = v
    · subst u
      simp
    · have hv : v.val ≠ u.val := fun he => h (Fin.ext he.symm)
      simp [h, hv]
  simp [getSet]

theorem rows_length (b : Bag n) : (rows b).length = 2 ^ b.length := by
  induction b with
  | nil => simp [rows_nil]
  | cons v vs ih =>
    rw [rows_cons, List.length_flatMap, List.length_cons, Nat.pow_succ, ← ih]
    simp only [List.length_cons, List.length_nil]
    generalize rows vs = rs
    simp

theorem rows_cover (b : Bag n) (x : Assignment n) : ∃ y ∈ rows b, Agree b x y := by
  induction b with
  | nil => exact ⟨fun _ => false, by simp [rows_nil], by simp [Agree]⟩
  | cons v vs ih =>
    obtain ⟨y, hy, he⟩ := ih
    let z (u : Fin n) := if u == v then x v else y u
    refine ⟨z, ?_, ?_⟩
    · simp only [rows_cons, List.mem_flatMap]
      refine ⟨y, hy, ?_⟩
      cases hv : x v <;> simp [z, hv]
    · intro u hu
      by_cases huv : u = v
      · simp [z, huv]
      · have hu' : u ∈ vs := (List.mem_cons.mp hu).resolve_left huv
        simpa [z, huv] using he u hu'

/-- Distinct bags generate each projected row at most once. -/
theorem rows_distinct (b : Bag n) (h : b.Nodup) :
    (rows b).Pairwise (fun x y => ¬ Agree b x y) := by
  induction b with
  | nil => simp [rows_nil]
  | cons v vs ih =>
    obtain ⟨hv, hn⟩ := List.nodup_cons.mp h
    rw [rows_cons, List.pairwise_flatMap]
    constructor
    · intro x _
      refine .cons (fun y hy he => ?_) (.cons (by simp) .nil)
      obtain rfl := List.mem_singleton.mp hy
      simpa using he v List.mem_cons_self
    · apply (ih hn).imp
      intro x y hxy x' hx' y' hy' he
      apply hxy
      intro u hu
      have huv : u ≠ v := fun eq => hv (eq ▸ hu)
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx' hy'
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
        simpa [huv] using he u (List.mem_cons_of_mem v hu)

def compatible (b : Bag n) (x y : Assignment n) : Bool :=
  b.all fun v => x v == y v

theorem compatible_iff (b : Bag n) (x y : Assignment n) :
    compatible b x y = true ↔ Agree b x y := by
  simp [compatible, Agree, List.all_eq_true]

theorem local_iff (cs : List (CNF.Clause (Fin n))) (x : Assignment n) :
    cs.all (CNF.Clause.eval x) = true ↔ Holds cs x :=
  List.all_eq_true

/-- Each recursive result is computed before the parent filter. -/
def table : Tree n → List (Assignment n)
  | .leaf b cs => (rows b).filter fun x => cs.all (CNF.Clause.eval x)
  | .fork b cs l r =>
    let lt := l.table
    let rt := r.table
    let lb := shared b l.bag
    let rb := shared b r.bag
    (rows b).filter fun x =>
      cs.all (CNF.Clause.eval x) &&
      lt.any (compatible lb x) &&
      rt.any (compatible rb x)

theorem extends_congr (t : Tree n) {x y : Assignment n} (he : Agree t.bag x y) :
    t.Extends x ↔ t.Extends y := by
  constructor
  · rintro ⟨a, ha, hs⟩
    exact ⟨a, fun v hv => (he v hv).symm.trans (ha v hv), hs⟩
  · rintro ⟨a, ha, hs⟩
    exact ⟨a, fun v hv => (he v hv).trans (ha v hv), hs⟩

theorem join_iff (t : Tree n) (b : Bag n) (x : Assignment n)
    (ih : ∀ y, y ∈ t.table ↔ y ∈ rows t.bag ∧ t.Extends y) :
    (t.table.any (compatible (shared b t.bag) x)) = true ↔
      ∃ y, Agree (shared b t.bag) x y ∧ t.Extends y := by
  simp only [List.any_eq_true, compatible_iff, ih]
  constructor
  · exact fun ⟨y, ⟨_, he⟩, ha⟩ => ⟨y, ha, he⟩
  · rintro ⟨y, ha, hy⟩
    obtain ⟨z, hz, he⟩ := rows_cover t.bag y
    exact ⟨z, ⟨hz, (t.extends_congr he).mp hy⟩,
      fun v hv => (ha v hv).trans (he v (mem_shared.mp hv).2)⟩

theorem mem_table (t : Tree n) (h : t.Valid) (x : Assignment n) :
    x ∈ t.table ↔ x ∈ rows t.bag ∧ t.Extends x := by
  induction t generalizing x with
  | leaf b cs =>
    simp only [table, bag, List.mem_filter, local_iff, extends_leaf b cs h.2]
  | fork b cs l r ihl ihr =>
    change x ∈ (rows b).filter (fun y => cs.all (CNF.Clause.eval y) &&
      l.table.any (compatible (shared b l.bag) y) &&
      r.table.any (compatible (shared b r.bag) y)) ↔ x ∈ rows b ∧ _
    simp only [List.mem_filter, Bool.and_eq_true, local_iff,
      join_iff l b x (fun y => ihl h.2.2.1 y), join_iff r b x (fun y => ihr h.2.2.2.1 y),
      extends_fork b cs l r h, and_assoc]

/-- Events occur at the actual short-circuit boundaries in the table computation. -/
inductive Event where
  | candidate
  | clause (empty : Bool)
  | literal
  | pair
  | bit
  deriving Repr, DecidableEq

namespace ObserverKernel

def scanWith (stop : Bool) (test : α → σ → Bool × σ) :
    List α → σ → Bool × σ
  | [], state => (!stop, state)
  | a :: as, state =>
    let (ok, next) := test a state
    if ok == stop then (stop, next) else scanWith stop test as next

private theorem scanWith_all (test : α → σ → Bool × σ) (p : α → Bool)
    (h : ∀ a s, (test a s).1 = p a) (xs : List α) (state : σ) :
    (scanWith false test xs state).1 = xs.all p := by
  induction xs generalizing state with
  | nil => rfl
  | cons a as ih =>
    simp only [scanWith, List.all_cons]
    rw [← h a state]
    cases test a state with
    | mk ok next => cases ok <;> simp [ih]

private theorem scanWith_any (test : α → σ → Bool × σ) (p : α → Bool)
    (h : ∀ a s, (test a s).1 = p a) (xs : List α) (state : σ) :
    (scanWith true test xs state).1 = xs.any p := by
  induction xs generalizing state with
  | nil => rfl
  | cons a as ih =>
    simp only [scanWith, List.any_cons]
    rw [← h a state]
    cases test a state with
    | mk ok next => cases ok <;> simp [ih]

def filterWith (test : α → σ → Bool × σ) : List α → σ → List α × σ
  | [], state => ([], state)
  | a :: as, state =>
    let (ok, next) := test a state
    let (rest, final) := filterWith test as next
    (if ok then a :: rest else rest, final)

private theorem filterWith_rows (test : α → σ → Bool × σ) (p : α → Bool)
    (h : ∀ a s, (test a s).1 = p a) (xs : List α) (state : σ) :
    (filterWith test xs state).1 = xs.filter p := by
  induction xs generalizing state with
  | nil => rfl
  | cons a as ih =>
    simp only [filterWith, List.filter_cons]
    rw [← h a state]
    cases test a state with
    | mk ok next => cases ok <;> simp [ih]

def clauseWith (o : EventObserver Event) (x : Assignment n)
    (c : CNF.Clause (Fin n)) (state : o.State) : Bool × o.State :=
  let literals := c.literals
  scanWith true (fun (v, p) s => (x v == p, o.observe s .literal))
    literals (o.observe state (.clause literals.isEmpty))

theorem clauseWith_ok (o : EventObserver Event) (x : Assignment n)
    (c : CNF.Clause (Fin n)) (state : o.State) :
    (clauseWith o x c state).1 = c.eval x := by
  rw [clauseWith, clause_eval_literals]
  apply scanWith_any
  rintro ⟨v, p⟩ state
  rfl

def localWith (o : EventObserver Event) (cs : List (CNF.Clause (Fin n)))
    (x : Assignment n) (state : o.State) : Bool × o.State :=
  scanWith false (clauseWith o x) cs state

theorem localWith_ok (o : EventObserver Event) (cs : List (CNF.Clause (Fin n)))
    (x : Assignment n) (state : o.State) :
    (localWith o cs x state).1 = cs.all (CNF.Clause.eval x) :=
  scanWith_all _ _ (clauseWith_ok o x) cs state

def pairWith (o : EventObserver Event) (keys : Bag n) (x y : Assignment n)
    (state : o.State) : Bool × o.State :=
  scanWith false (fun v s => (x v == y v, o.observe s .bit)) keys (o.observe state .pair)

theorem pairWith_ok (o : EventObserver Event) (keys : Bag n) (x y : Assignment n)
    (state : o.State) : (pairWith o keys x y state).1 = compatible keys x y := by
  unfold pairWith compatible
  apply scanWith_all
  intros
  rfl

def joinWith (o : EventObserver Event) (keys : Bag n) (child : List (Assignment n))
    (x : Assignment n) (state : o.State) : Bool × o.State :=
  scanWith true (pairWith o keys x) child state

theorem joinWith_ok (o : EventObserver Event) (keys : Bag n)
    (child : List (Assignment n)) (x : Assignment n) (state : o.State) :
    (joinWith o keys child x state).1 = child.any (compatible keys x) :=
  scanWith_any _ _ (pairWith_ok o keys x) _ _

def forkWith (o : EventObserver Event) (cs : List (CNF.Clause (Fin n)))
    (lb rb : Bag n) (lt rt : List (Assignment n)) (x : Assignment n)
    (state : o.State) : Bool × o.State :=
  scanWith false (fun test s => test s)
    [localWith o cs x, joinWith o lb lt x, joinWith o rb rt x] state

private theorem forkWith_ok (o : EventObserver Event) (cs : List (CNF.Clause (Fin n)))
    (lb rb : Bag n) (lt rt : List (Assignment n)) (x : Assignment n) (state : o.State) :
    (forkWith o cs lb rb lt rt x state).1 =
      (cs.all (CNF.Clause.eval x) && lt.any (compatible lb x) && rt.any (compatible rb x)) := by
  unfold forkWith
  cases hl : localWith o cs x state with
  | mk ok next =>
    have hlocal := localWith_ok o cs x state
    simp only [hl] at hlocal
    cases ok
    · simp [scanWith, hl, ← hlocal]
    · cases hj : joinWith o lb lt x next with
      | mk ok after =>
        have hjoin := joinWith_ok o lb lt x next
        simp only [hj] at hjoin
        cases ok <;> simp [scanWith, hl, hj, ← hlocal, ← hjoin, ← joinWith_ok o rb rt x after]
        cases (joinWith o rb rt x after).1 <;> rfl

def tableWith (o : EventObserver Event) :
    Tree n → o.State → List (Assignment n) × o.State
  | .leaf b cs, state =>
    filterWith (fun x s => localWith o cs x (o.observe s .candidate)) (rows b) state
  | .fork b cs l r, state =>
    let (lt, next) := tableWith o l state
    let (rt, after) := tableWith o r next
    let lb := shared b l.bag
    let rb := shared b r.bag
    filterWith (fun x s => forkWith o cs lb rb lt rt x (o.observe s .candidate))
      (rows b) after

theorem tableWith_rows (o : EventObserver Event) (t : Tree n) (state : o.State) :
    (tableWith o t state).1 = t.table := by
  induction t generalizing state with
  | leaf b cs =>
    exact filterWith_rows _ _ (fun x s => localWith_ok o cs x (o.observe s .candidate)) _ _
  | fork b cs l r ihl ihr =>
    simp only [tableWith, table]
    rw [filterWith_rows _ _ (fun x s => forkWith_ok o cs _ _ _ _ x
      (o.observe s .candidate)), ihl, ihr]

end ObserverKernel

open ObserverKernel

/-- Run the ordered table computation with an arbitrary interpreter. -/
def runWithObserver (t : Tree n) (o : EventObserver Event) :
    List (Assignment n) × o.State :=
  tableWith o t o.initial

theorem runWithObserver_rows (t : Tree n) (o : EventObserver Event) :
    (t.runWithObserver o).1 = t.table :=
  tableWith_rows o t o.initial

theorem runWithObserver_independent (t : Tree n) (left right : EventObserver Event) :
    (t.runWithObserver left).1 = (t.runWithObserver right).1 := by
  rw [runWithObserver_rows, runWithObserver_rows]

def observedTable (t : Tree n) : List (Assignment n) :=
  (t.runWithObserver (EventObserver.noOp Event)).1

theorem observedTable_eq (t : Tree n) : t.observedTable = t.table :=
  t.runWithObserver_rows _

def decideSAT (t : Tree n) : Bool := !t.observedTable.isEmpty

theorem decideSAT_eq (t : Tree n) : t.decideSAT = !t.table.isEmpty := by
  rw [decideSAT, observedTable_eq]

def Covers (t : Tree n) (f : CNF (Fin n)) : Prop :=
  ∀ c, c ∈ t.clauses ↔ c ∈ f.clauses

theorem decideSAT_correct (t : Tree n) (h : t.Valid) (f : CNF (Fin n)) (hc : t.Covers f) :
    t.decideSAT = true ↔ ∃ x, f.eval x = true := by
  have eval_iff (x : Assignment n) : f.eval x = true ↔ Holds t.clauses x := by
    simp only [CNF.eval, Array.all_eq_true, Holds]
    constructor
    · intro he c hm
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ((hc c).mp hm)
      exact he i hi
    · intro he i hi
      exact he _ ((hc _).mpr (Array.getElem_mem hi))
  simp only [eval_iff, decideSAT_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, _, hy⟩ := ((t.mem_table h x).mp hx).2
    exact ⟨y, hy⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, he⟩ := rows_cover t.bag x
    exact ⟨y, (t.mem_table h y).mpr ⟨hy, x, fun v hv => (he v hv).symm, hx⟩⟩

/-- The tree can carry the clause occurrences directly, including duplicates. -/
def formula (t : Tree n) : CNF (Fin n) := ⟨t.clauses.toArray⟩

theorem covers_formula (t : Tree n) : t.Covers t.formula := by
  intro c
  simp [formula]

theorem decideSAT_formula (t : Tree n) (h : t.Valid) :
    t.decideSAT = true ↔ ∃ x, t.formula.Sat x :=
  t.decideSAT_correct h t.formula t.covers_formula

/-- Check local ownership and edge cuts before the solver is used on untrusted input. -/
def ownedCheck (b : Bag n) (cs : List (CNF.Clause (Fin n))) : Bool :=
  cs.all fun c => c.literals.all fun lit => b.contains lit.1

theorem ownedCheck_iff (b : Bag n) (cs : List (CNF.Clause (Fin n))) :
    ownedCheck b cs = true ↔ Owned b cs := by
  simp only [ownedCheck, List.all_eq_true, List.contains_iff_mem, Owned,
    CNF.Clause.VarMem_iff_exists_mem_literals]
  constructor
  · rintro h c hc v ⟨p, hp⟩
    exact h c hc (v, p) hp
  · rintro h c hc ⟨v, p⟩ hp
    exact h c hc v ⟨p, hp⟩

def validCheck : Tree n → Bool
  | .leaf b cs => decide b.Nodup && ownedCheck b cs
  | .fork b cs l r =>
    decide b.Nodup && ownedCheck b cs && l.validCheck && r.validCheck &&
    b.all (fun v => !l.vars.contains v || l.bag.contains v) &&
    b.all (fun v => !r.vars.contains v || r.bag.contains v) &&
    l.vars.all (fun v => !r.vars.contains v || b.contains v)

theorem validCheck_iff (t : Tree n) : t.validCheck = true ↔ t.Valid := by
  induction t with
  | leaf b cs => simp only [validCheck, Bool.and_eq_true, decide_eq_true_eq, ownedCheck_iff, Valid]
  | fork b cs l r ihl ihr =>
    have impCheck (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
      cases a <;> cases b <;> decide
    simp only [validCheck, Bool.and_eq_true, decide_eq_true_eq, ownedCheck_iff, ihl, ihr,
      List.all_eq_true, impCheck, List.contains_iff_mem, Valid, and_assoc]

end Tree
end Incidence.BoundedSAT
