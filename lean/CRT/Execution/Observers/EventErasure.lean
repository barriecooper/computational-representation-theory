module

public import CRT.Execution.Observers.EventStaging

/-!
# Selective construction of event payloads

A support chooses occurrences and fields by event kind. For example, a
counter may need an occurrence but neither payload. Dropping that occurrence
would suppress the update as well. The successor depends on neither choice.

Use `Program.compile_correct` for an observer designed to read reduced packets.
To recover the result of an existing full observer, prove `Factors` and apply
`Program.compile_factorised`. These equalities concern results, not speed.
-/

@[expose] public section

namespace Incidence.Instrumentation.EventErasure

/-- Static requirements for an occurrence and two independently typed fields.
Field bits are consulted only when the occurrence bit is set. -/
structure Mask where
  occurrence : Bool
  first : Bool
  second : Bool

/-- Assign a retention mask to each event kind. -/
abbrev Support (kinds : Nat) := Fin kinds → Mask

namespace Support

def empty : Support n := fun _ => ⟨false, false, false⟩
/-- Retain every occurrence and both fields. -/
def full : Support n := fun _ => ⟨true, true, true⟩

def union (a b : Support n) : Support n := fun k =>
  let x := a k
  let y := b k
  ⟨x.occurrence || y.occurrence,
    (x.occurrence && x.first) || (y.occurrence && y.first),
    (x.occurrence && x.second) || (y.occurrence && y.second)⟩

def restrict (a b : Support n) : Support n := fun k =>
  ⟨(a k).occurrence && (b k).occurrence, (a k).first && (b k).first,
    (a k).second && (b k).second⟩

def Includes (large small : Support n) : Prop :=
  ∀ k, ((small k).occurrence = true → (large k).occurrence = true) ∧
    ((small k).occurrence = true → (small k).first = true → (large k).first = true) ∧
    ((small k).occurrence = true → (small k).second = true → (large k).second = true)

def includesBool (large small : Support n) : Bool :=
  (List.finRange n).all fun k => decide
    (((small k).occurrence = true → (large k).occurrence = true) ∧
      ((small k).occurrence = true → (small k).first = true → (large k).first = true) ∧
      ((small k).occurrence = true → (small k).second = true → (large k).second = true))

theorem includesBool_correct (large small : Support n) :
    large.includesBool small = true ↔ large.Includes small := by
  simp only [includesBool, Includes, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq]

theorem union_left (a b : Support n) : (a.union b).Includes a := by
  intro k
  simp [union]
  grind

theorem union_right (a b : Support n) : (a.union b).Includes b := by
  intro k
  simp [union]
  grind

theorem includes_refl (a : Support n) : a.Includes a := by
  intro k
  exact ⟨id, fun _ => id, fun _ => id⟩

theorem includes_trans {a b c : Support n} (hab : a.Includes b) (hbc : b.Includes c) :
    a.Includes c := by
  intro k
  obtain ⟨abo, abf, abs⟩ := hab k
  obtain ⟨bco, bcf, bcs⟩ := hbc k
  exact ⟨fun h => abo (bco h), fun h f => abf (bco h) (bcf h f),
    fun h s => abs (bco h) (bcs h s)⟩

theorem union_least {a b c : Support n} (ha : c.Includes a) (hb : c.Includes b) :
    c.Includes (a.union b) := by
  intro k
  obtain ⟨hao, haf, has⟩ := ha k
  obtain ⟨hbo, hbf, hbs⟩ := hb k
  simp [union]
  grind

theorem includes_empty (a : Support n) : a.Includes empty := by
  intro k
  simp [empty]

theorem full_includes (a : Support n) : full.Includes a := by
  intro k
  simp [full]

end Support

/-- Decide whether any kind has a retained occurrence. Field bits of omitted
kinds have no effect. -/
def Support.isEmpty (need : Support n) : Bool :=
  (List.finRange n).all fun k => !(need k).occurrence

theorem Support.isEmpty_iff (need : Support n) :
    need.isEmpty = true ↔ ∀ k, (need k).occurrence = false := by
  simp [Support.isEmpty, List.all_eq_true]

/-- Use a materialised finite support as an indexed lookup. -/
def Support.lookup (table : Vector Mask n) : Support n := fun k => table[k.val]

theorem Support.lookup_ofFn (need : Support n) :
    Support.lookup (Vector.ofFn need) = need := by
  funext k
  simp [Support.lookup]

/-- A packet records an occurrence even if both of its fields are absent. -/
structure Packet {n : Nat} (A B : Fin n → Type) where
  kind : Fin n
  first : Option (A kind)
  second : Option (B kind)

variable {n : Nat} {A B : Fin n → Type}

/-- Drop excluded occurrences and clear unrequested fields of retained packets. -/
def Packet.project (need : Support n) (p : Packet A B) : Option (Packet A B) :=
  let m := need p.kind
  if m.occurrence then
    some ⟨p.kind, if m.first then p.first else none, if m.second then p.second else none⟩
  else none

theorem Packet.project_restrict (a b : Support n) (p : Packet A B) :
    (p.project a).bind (Packet.project b) = p.project (a.restrict b) := by
  obtain ⟨k, x, y⟩ := p
  cases ha : a k with | mk ao af ag =>
  cases hb : b k with | mk bo bf bs =>
  cases ao <;> cases bo <;> cases af <;> cases bf <;> cases ag <;> cases bs <;>
    simp [Packet.project, Support.restrict, ha, hb]

theorem Packet.project_of_includes {a b : Support n} (h : a.Includes b)
    (p : Packet A B) :
    (p.project a).bind (Packet.project b) = p.project b := by
  rw [Packet.project_restrict]
  obtain ⟨k, x, y⟩ := p
  obtain ⟨ho, hf, hs⟩ := h k
  by_cases hb : (b k).occurrence = true
  · have hfirst : ((a k).first && (b k).first) = (b k).first := by
      by_cases hf' : (b k).first = true <;> simp_all
    have hsecond : ((a k).second && (b k).second) = (b k).second := by
      by_cases hs' : (b k).second = true <;> simp_all
    simp [Packet.project, Support.restrict, hb, ho hb, hfirst, hsecond]
  · have hb' : (b k).occurrence = false := Bool.eq_false_iff.mpr hb
    simp [Packet.project, Support.restrict, hb']

/-- A full observer update factors through its declared projection, including
the identity update when a kind is dropped. The witness is supplied by the
observer author. -/
def Factors (need : Support n) {X : Type}
    (fullUpdate reducedUpdate : X → Packet A B → X) : Prop :=
  ∀ x e, fullUpdate x e = ((e.project need).map (reducedUpdate x)).getD x

/-- Endpoint-derived tags are separate from independent, pure producers. Each
producer depends only on the selected kind and the two transition endpoints. -/
structure Program (S : Type) {n : Nat} (A B : Fin n → Type) where
  next : S → Option S
  kind : S → S → Fin n
  first : (k : Fin n) → S → S → A k
  second : (k : Fin n) → S → S → B k

namespace Program

/-- Construct exactly the fields selected by the two flags. -/
@[inline] def packet (p : Program S A B) (k : Fin n) (s t : S)
    (first second : Bool) : Packet A B :=
  ⟨k, if first then some (p.first k s t) else none,
      if second then some (p.second k s t) else none⟩

/-- Emit both fields after every successful step. -/
def full (p : Program S A B) : StagedStep S (Packet A B) :=
  ⟨p.next, fun s t => p.packet (p.kind s t) s t true true⟩

/-- Branch before evaluating either producer. The full path uses the same
producers and mathematical successor. -/
def emit (p : Program S A B) (need : Support n) (s t : S) : Option (Packet A B) :=
  let k := p.kind s t
  let m := need k
  if m.occurrence then some (p.packet k s t m.first m.second) else none

/-- Selective emission equals projection of the full packet. -/
theorem emit_correct (p : Program S A B) (need : Support n) (s t : S) :
    p.emit need s t = (p.full.emit s t).project need := rfl

/-- Package the projection law for the staged step. -/
def specialise (p : Program S A B) (need : Support n) :
    p.full.Projection (Packet.project need) :=
  ⟨p.emit need, fun s t _ => p.emit_correct need s t⟩

/-- Accumulate the observer across selectively emitted packets. -/
def run (p : Program S A B) (need : Support n) (o : EventObserver (Packet A B))
    (fuel : Nat) (s : S) (x : o.State) : S × o.State :=
  let step := fun s => (p.next s).map (fun t => (t, p.emit need s t))
  runObserved step (o.project id) fuel s x

/-- Compare selective construction with projecting each full packet before
observation. No claim about an unprojected observer is needed here. -/
theorem run_correct (p : Program S A B) (need : Support n)
    (o : EventObserver (Packet A B)) (fuel : Nat) (s : S) (x : o.State) :
    p.run need o fuel s x = runObserved p.full.step (o.project (Packet.project need)) fuel s x :=
  (p.specialise need).correct_run o fuel s x

theorem run_empty (p : Program S A B) (o : EventObserver (Packet A B))
    (fuel : Nat) (s : S) (x : o.State) :
    p.run Support.empty o fuel s x = (StagedStep.runErased p.next fuel s, x) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    cases h : p.next s <;>
      simp_all [run, emit, Support.empty,
        runObserved, EventObserver.project, StagedStep.runErased]

/-- Construct an executable runner, checking once for a completely erased
support. That path never calls the tag, mask or payload functions at run time. -/
def compile (p : Program S A B) (need : Support n) (o : EventObserver (Packet A B)) :
    Nat → S → o.State → S × o.State :=
  if need.isEmpty then fun fuel s x => (StagedStep.runErased p.next fuel s, x)
  else
    let table := Vector.ofFn need
    p.run (Support.lookup table) o

theorem compile_correct (p : Program S A B) (need : Support n) (o : EventObserver (Packet A B))
    (fuel : Nat) (s : S) (x : o.State) :
    p.compile need o fuel s x = p.run need o fuel s x := by
  by_cases h : need.isEmpty = true
  · simp only [compile, h, ite_true]
    have omitted := (Support.isEmpty_iff need).mp h
    induction fuel generalizing s with
    | zero => rfl
    | succ fuel ih =>
      cases hnext : p.next s <;>
        simp_all [run, emit,
          runObserved, EventObserver.project, StagedStep.runErased]
  · simp [compile, h, Support.lookup_ofFn]

/-- Replace full observation even in the middle of a run. The factorization
must work at every state and packet, including identity updates for dropped
kinds. Agreement only at the initial state would not suffice. -/
theorem compile_factorised (p : Program S A B) (need : Support n) {X : Type}
    (initial : X) {fullUpdate reducedUpdate : X → Packet A B → X}
    (h : Factors need fullUpdate reducedUpdate) (fuel : Nat) (s : S) (x : X) :
    p.compile need ⟨X, initial, reducedUpdate⟩ fuel s x =
      runObserved p.full.step ⟨X, initial, fullUpdate⟩ fuel s x := by
  rw [compile_correct, run_correct]
  have equivalent := runObserved_simulate p.full.step
    ((⟨X, initial, reducedUpdate⟩ : EventObserver (Packet A B)).project (Packet.project need))
    ⟨X, initial, fullUpdate⟩ Eq (by
      intro u v e huv
      subst v
      change ((⟨X, initial, reducedUpdate⟩ : EventObserver (Packet A B)).project
        (Packet.project need)).observe u e = fullUpdate u e
      rw [h u e]
      cases he : e.project need <;> simp [EventObserver.project, he])
    fuel s x x rfl
  exact Prod.ext equivalent.1 equivalent.2

theorem run_state (p : Program S A B) (need : Support n) (o : EventObserver (Packet A B))
    (fuel : Nat) (s : S) (x : o.State) :
    (p.run need o fuel s x).1 = StagedStep.runErased p.next fuel s := by
  rw [run_correct]
  exact (StagedStep.runErased_correct p.full (o.project (Packet.project need)) fuel s x).symm

theorem run_full (p : Program S A B) (o : EventObserver (Packet A B))
    (fuel : Nat) (s : S) (x : o.State) :
    p.run Support.full o fuel s x = runObserved p.full.step o fuel s x := by
  induction fuel generalizing s x with
  | zero => rfl
  | succ fuel ih =>
    rw [run_correct]
    cases h : p.next s with
    | none => simp [runObserved, StagedStep.step, full, h]
    | some t =>
      simp [runObserved, StagedStep.step, full, h, EventObserver.project,
        Packet.project, Support.full]

theorem emit_restrict (p : Program S A B) (a b : Support n) (s t : S) :
    (p.emit a s t).bind (Packet.project b) = p.emit (a.restrict b) s t := by
  rw [emit_correct, emit_correct, Packet.project_restrict]

theorem run_project (p : Program S A B) (large small : Support n)
    (h : large.Includes small) (o : EventObserver (Packet A B))
    (fuel : Nat) (s : S) (x : o.State) :
    p.run large (o.project (Packet.project small)) fuel s x = p.run small o fuel s x := by
  rw [run_correct, run_correct]
  have updates (x : o.State) (e : Packet A B) :
      ((o.project (Packet.project small)).project (Packet.project large)).observe x e =
        (o.project (Packet.project small)).observe x e := by
    rw [EventObserver.project_comp_update]
    simp only [EventObserver.project, Packet.project_of_includes h]
  induction fuel generalizing s x with
  | zero => rfl
  | succ fuel ih =>
    cases step : p.full.step s with
    | none => simp [runObserved, step]
    | some pair =>
      obtain ⟨t, e⟩ := pair
      simp only [runObserved, step]
      change runObserved p.full.step _ fuel t
          (((o.project (Packet.project small)).project (Packet.project large)).observe x e) =
        runObserved p.full.step _ fuel t ((o.project (Packet.project small)).observe x e)
      rw [updates]
      exact ih t _

/-- Each component can consume only its projection in this combined execution. -/
def runProduct (p : Program S A B) (a b : Support n) (o q : EventObserver (Packet A B))
    (fuel : Nat) (s : S) (x : o.State) (y : q.State) : S × (o.State × q.State) :=
  let aTable := Vector.ofFn a
  let bTable := Vector.ofFn b
  let a := Support.lookup aTable
  let b := Support.lookup bTable
  p.compile (a.union b) ((o.project (Packet.project a)).product (q.project (Packet.project b)))
    fuel s (x, y)

/-- Tabulating support changes the representation of the lookup only. -/
theorem runProduct_eq_compile (p : Program S A B) (a b : Support n)
    (o q : EventObserver (Packet A B)) (fuel : Nat) (s : S) (x : o.State) (y : q.State) :
    p.runProduct a b o q fuel s x y =
      p.compile (a.union b) ((o.project (Packet.project a)).product (q.project (Packet.project b)))
        fuel s (x, y) := by
  have tables : (Support.lookup (Vector.ofFn a), Support.lookup (Vector.ofFn b)) = (a, b) :=
    Prod.ext (Support.lookup_ofFn a) (Support.lookup_ofFn b)
  have untable := congrArg (fun needs : Support n × Support n =>
    show S × (o.State × q.State) from
    p.compile (needs.1.union needs.2)
      ((o.project (Packet.project needs.1)).product (q.project (Packet.project needs.2)))
      fuel s (x, y)) tables
  exact untable

theorem runProduct_correct (p : Program S A B) (a b : Support n)
    (o q : EventObserver (Packet A B)) (fuel : Nat) (s : S) (x : o.State) (y : q.State) :
    p.runProduct a b o q fuel s x y =
      ((p.run a o fuel s x).1, (p.run a o fuel s x).2, (p.run b q fuel s y).2) := by
  let l := o.project (Packet.project a)
  let r := q.project (Packet.project b)
  let union := Packet.project (A := A) (B := B) (a.union b)
  have distribute :
      runObserved p.full.step ((l.product r).project union) fuel s (x, y) =
        runObserved p.full.step ((l.project union).product (r.project union)) fuel s (x, y) := by
    apply Prod.ext
    all_goals
      have h := runObserved_simulate p.full.step ((l.product r).project union)
        ((l.project union).product (r.project union)) Eq (by
          intro u v e huv
          subst v
          cases he : union e <;> simp [EventObserver.project, EventObserver.product, he])
        fuel s (x, y) (x, y) rfl
    · exact h.1
    · exact h.2
  have left := p.run_project (a.union b) a (Support.union_left a b) o fuel s x
  have right := p.run_project (a.union b) b (Support.union_right a b) q fuel s y
  rw [run_correct] at left right
  rw [runProduct_eq_compile]
  rw [compile_correct, run_correct]
  change runObserved p.full.step ((l.product r).project union) fuel s (x, y) = _
  rw [distribute, runObserved_product]
  change ((runObserved p.full.step (l.project union) fuel s x).1,
    (runObserved p.full.step (l.project union) fuel s x).2,
    (runObserved p.full.step (r.project union) fuel s y).2) = _
  rw [left, right]

end Program
end Incidence.Instrumentation.EventErasure
