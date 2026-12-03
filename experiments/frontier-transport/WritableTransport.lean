import Incidence.BoundedTM0
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import CslibFrontier.Computability.Circuit.Boolean.Tableau.Correct

namespace WritableTransport

open Turing Turing.MultiTapeTM Incidence.BoundedTM0

def decode : Option Bool → Code 2
  | none => 0
  | some false => 1
  | some true => 2

def symbol (a : Code 2) : Option Bool :=
  if a = 0 then none else some (a = 2)

@[simp] theorem decode_symbol (a : Code 2) : decode (symbol a) = a := by
  obtain ⟨n, hn⟩ := a
  have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

@[simp] theorem symbol_decode (b : Option Bool) : symbol (decode b) = b := by
  cases b with
  | none => rfl
  | some b => cases b <;> rfl

def encode (x : List Bool) : List (Code 2) := x.map (decode ∘ some)

abbrev Control (q budget : Nat) := (Code q × Fin (budget + 1)) ⊕ Bool

def start (budget : Nat) : Control q budget := .inl (0, ⟨budget, by omega⟩)

def finish (accept : Bool) : Turing.Action 1 Bool (Control q budget) :=
  ⟨0, fun _ => (none, 0), if accept then some true else none, none⟩

def workAction : TM0.Stmt (Code 2) → Option (Option Bool) × SignType
  | .write a => (some (symbol a), 0)
  | .move .left => (none, .neg)
  | .move .right => (none, .pos)

/-- The right summand holds the two initialization states. True copies and false rewinds. -/
def transition (m : Table q 2) (s : Control q budget) (input : Option Bool)
    (work : Fin 1 → Option Bool) : Turing.Action 1 Bool (Control q budget) :=
  match s with
  | .inr true =>
    match input with
    | some b => ⟨.pos, fun _ => (some (some b), .pos), none, some (.inr true)⟩
    | none => ⟨0, fun _ => (none, .neg), none, some (.inr false)⟩
  | .inr false =>
    match work 0 with
    | some _ => ⟨0, fun _ => (none, .neg), none, some (.inr false)⟩
    | none => ⟨0, fun _ => (none, .pos), none, some (start budget)⟩
  | .inl (state, fuel) =>
    match lookup m state (decode (work 0)) with
    | .inl result => finish (decide (result = .accepted))
    | .inr (next, stmt) =>
      if h : 0 < fuel.val then
        ⟨0, fun _ => workAction stmt, none, some (.inl (next, ⟨fuel.val - 1, by omega⟩))⟩
      else finish false

def machine (m : Table q 2) (budget : Nat) : MultiTapeTM 1 Bool (Control q budget) :=
  .ofTr (.inr true) (transition m)

/-- The relation compares every absolute cell, including negative and blank cells. -/
structure Represents {x : List Bool} {budget : Nat}
    (s : Config q 2) (c : Cfg 1 Bool (Control q budget) x)
    (remaining : Fin (budget + 1)) : Prop where
  state : c.state = some (.inl (s.relative.q, remaining))
  head : c.workTapePos 0 = s.head
  tape : ∀ i, c.workTapes 0 i = symbol (read s i)
  empty : c.output = []

private theorem step_eq {x : List Bool} {budget : Nat} {m : Table q 2}
    {c : Cfg 1 Bool (Control q budget) x} {s} (h : c.state = some s) :
    (machine m budget).step c = (transition m s c.inputSymbol c.workTapeSymbols).apply c := by
  rw [step_of_state h]
  simp [machine]

private theorem inspect_eq {x : List Bool} {budget : Nat} {m : Table q 2}
    {c : Cfg 1 Bool (Control q budget) x} {s r} (h : Represents s c r) :
    lookup m s.relative.q (decode (c.workTapeSymbols 0)) = inspect m s := by
  rw [Cfg.workTapeSymbols, h.head, h.tape, decode_symbol]
  simp [inspect, Incidence.BoundedTM0.read]

/-- One action implements each successful local write or move. -/
theorem simulate_step {x : List Bool} {m : Table q 2} {budget : Nat}
    {s : Config q 2} {c : Cfg 1 Bool (Control q budget) x} {r a}
    (h : Represents s c r) (hr : 0 < r.val) (hs : inspect m s = .inr a) :
    Represents (advance s a) ((machine m budget).step c) ⟨r.val - 1, by omega⟩ := by
  obtain ⟨next, stmt⟩ := a
  rw [step_eq h.state]
  simp only [transition, inspect_eq h, hs, dite_eq_left hr]
  cases stmt with
  | write b =>
    refine ⟨rfl, by simp [Action.apply, workAction, advance, h.head], ?_, by simp [h.empty]⟩
    intro i
    by_cases hi : i = s.head
    · subst i
      simp [Action.apply, workAction, h.head, advance, Incidence.BoundedTM0.read]
      rfl
    · simp [Action.apply, workAction, h.head, Function.update_of_ne hi,
        h.tape, advance_local s (next, .write b) i hi]
  | move d =>
    cases d <;>
      refine ⟨rfl, by simp [Action.apply, workAction, h.head, advance, SignType.cast, sub_eq_add_neg],
        ?_, by simp [h.empty]⟩
    · intro i
      change c.workTapes 0 i = _
      rw [h.tape]
      congr 1
      simp only [Incidence.BoundedTM0.read, advance, Tape.move_left_nth]
      congr 1
      omega
    · intro i
      change c.workTapes 0 i = _
      rw [h.tape]
      congr 1
      simp only [Incidence.BoundedTM0.read, advance, Tape.move_right_nth]
      congr 1
      omega

theorem simulate_legal {x : List Bool} {m : Table q 2} {budget : Nat}
    {s u : Config q 2} {events : List Packet} (path : Legal m s events u)
    {c : Cfg 1 Bool (Control q budget) x} {r}
    (h : Represents s c r) (bound : events.length ≤ r.val) :
    Represents u ((machine m budget).runFrom c events.length)
      ⟨r.val - events.length, by omega⟩ := by
  induction path generalizing c r with
  | nil => simpa [MultiTapeTM.runFrom] using h
  | @cons action s t u events hs dest rest ih =>
    cases dest
    have hlen : events.length + 1 ≤ r.val := bound
    have hd := simulate_step h (by omega) hs
    have hi := ih hd (by dsimp; omega)
    simp only [List.length_cons]
    have he : (machine m budget).runFrom c (events.length + 1) =
        (machine m budget).runFrom ((machine m budget).step c) events.length := by
      rw [Nat.add_comm _ 1, runFrom_add, runFrom_one]
    have hf : (⟨r.val - 1 - events.length, by omega⟩ : Fin (budget + 1)) =
        ⟨r.val - (events.length + 1), by omega⟩ := Fin.ext (by dsimp; omega)
    simpa only [he, ← hf] using hi

private def prefixTape (x : List Bool) (n : Nat) (i : Int) : Option Bool :=
  if 0 ≤ i ∧ i < n then x[i.toNat]? else none

private theorem copy_prefix {x : List Bool} (m : Table q 2) (fuel n : Nat)
    (hn : n ≤ x.length) :
    let c := (machine m fuel).runFrom ((machine m fuel).initCfg x) n
    c.state = some (.inr true) ∧ c.inputPos.val = 1 + n ∧
      c.workTapePos 0 = n ∧ (∀ i, c.workTapes 0 i = prefixTape x n i) ∧ c.output = [] := by
  induction n with
  | zero =>
    refine ⟨rfl, rfl, rfl, ?_, rfl⟩
    intro i
    change none = prefixTape x 0 i
    unfold prefixTape
    split
    · omega
    · rfl
  | succ n ih =>
    obtain ⟨state, pos, head, tape, out⟩ := ih (by omega)
    have hlt : n < x.length := by omega
    have hr := inputSymbolInner n pos hlt
    rw [runFrom_succ, step_eq state]
    simp only [hr, transition]
    refine ⟨rfl, ?_, ?_, ?_, by simpa only [Action.apply_output, Option.toList_none, List.append_nil] using out⟩
    · simp only [Action.apply_inputPos]
      rw [moveInputPos_pos_of_ne_right _ (by rw [pos]; omega)]
      change _ + 1 = _
      rw [pos]
      omega
    · change _ + (1 : Int) = _
      rw [head]
      omega
    · intro i
      let c := (machine m fuel).runFrom ((machine m fuel).initCfg x) n
      change Function.update (c.workTapes 0) (c.workTapePos 0) (some x[n]) i = _
      rw [head]
      by_cases hi : i = n
      · subst i
        simp [prefixTape, List.getElem?_eq_getElem hlt]
      · rw [Function.update_of_ne hi, tape]
        have hiff : (0 ≤ i ∧ i < (n : Int)) ↔ (0 ≤ i ∧ i < (n + 1 : Nat)) := by
          omega
        simp only [prefixTape, hiff]

private theorem rewind {x : List Bool} {m : Table q 2} {fuel : Nat}
    (n : Nat) (hn : n ≤ x.length) {c : Cfg 1 Bool (Control q fuel) x}
    (state : c.state = some (.inr false)) (head : c.workTapePos 0 = (n : Int) - 1)
    (tape : ∀ i, c.workTapes 0 i = prefixTape x x.length i) (out : c.output = []) :
    let d := (machine m fuel).runFrom c (n + 1)
    d.state = some (start fuel) ∧ d.workTapePos 0 = 0 ∧
      (∀ i, d.workTapes 0 i = prefixTape x x.length i) ∧ d.output = [] := by
  induction n generalizing c with
  | zero =>
    have hr : c.workTapeSymbols 0 = none := by
      rw [Cfg.workTapeSymbols, head, tape]
      simp [prefixTape]
    rw [runFrom_one, step_eq state]
    simp only [transition, hr]
    exact ⟨rfl, by simp [Action.apply, head, SignType.cast], tape, by simp [out]⟩
  | succ n ih =>
    have hlt : n < x.length := by omega
    have hr : c.workTapeSymbols 0 = some x[n] := by
      rw [Cfg.workTapeSymbols, head, tape, show ((n + 1 : Nat) : Int) - 1 = n by omega]
      simp [prefixTape, hlt]
    rw [Nat.add_comm _ 1, runFrom_add, runFrom_one, step_eq state]
    simp only [transition, hr]
    let a : Turing.Action 1 Bool (Control q fuel) :=
      ⟨0, fun _ => (none, .neg), none, some (.inr false)⟩
    exact ih (by omega) (c := a.apply c) rfl
      (by change c.workTapePos 0 + (-1) = _; rw [head]; omega) tape (by simp [a, out])

private theorem initial_cell (x : List Bool) (i : Int) :
    symbol (read (initial (q := q) (encode x)) i) = prefixTape x x.length i := by
  cases i with
  | negSucc n => simp [initial_read_left, symbol, prefixTape]
  | ofNat n =>
    change symbol (Incidence.BoundedTM0.read (initial (q := q) (encode x)) (n : Int)) = _
    rw [initial_read_nat]
    by_cases h : n < x.length
    · have he : n < (encode x).length := by simpa [encode] using h
      rw [List.getI_eq_getElem _ he]
      simp [encode, prefixTape, h]
    · rw [List.getI_eq_default _ (by simpa [encode] using Nat.le_of_not_gt h)]
      simp [prefixTape, h, symbol]

/-- Initialization is an actual run from blank work tape. There are n copies,
one turn, n left movements over the word, and one move back to cell zero. -/
def initTime (x : List Bool) : Nat := x.length + 1 + (x.length + 1)

theorem initialization_represents (m : Table q 2) (x : List Bool) (fuel : Nat) :
    Represents (initial (q := q) (encode x))
      ((machine m fuel).runFrom ((machine m fuel).initCfg x) (initTime x))
      ⟨fuel, by omega⟩ := by
  obtain ⟨state, pos, head, tape, out⟩ := copy_prefix m fuel x.length (Nat.le_refl _)
  let c := (machine m fuel).runFrom ((machine m fuel).initCfg x) x.length
  have hr : c.inputSymbol = none :=
    inputSymbol_eq_none_of_boundary (Or.inr (by rw [pos]; omega))
  have hrun : (machine m fuel).runFrom ((machine m fuel).initCfg x) (initTime x) =
      (machine m fuel).runFrom ((machine m fuel).step c) (x.length + 1) := by
    unfold initTime
    rw [runFrom_add, runFrom_succ ((machine m fuel).initCfg x) x.length]
  rw [hrun, step_eq state]
  change Represents _ ((machine m fuel).runFrom
    ((transition m (.inr true) c.inputSymbol c.workTapeSymbols).apply c) (x.length + 1)) _
  rw [hr]
  obtain ⟨hs, hh, ht, he⟩ :=
    rewind x.length (Nat.le_refl _)
      (c := (transition (budget := fuel) m (.inr true) none c.workTapeSymbols).apply c)
      rfl (by change c.workTapePos 0 + (-1) = _; rw [head]; omega) tape
      (by change c.output ++ [] = []; rw [List.append_nil]; exact out)
  exact ⟨hs, hh, fun i => (ht i).trans (initial_cell x i).symm, he⟩

private theorem run_finish {x : List Bool} {m : Table q 2} {budget : Nat}
    {c : Cfg 1 Bool (Control q budget) x} {accept : Bool}
    (he : c.output = []) (h : (machine m budget).step c = (finish accept).apply c)
    (t : Nat) :
    let d := (machine m budget).runFrom c (t + 1)
    d.Halted ∧ d.output = if accept then [true] else [] := by
  have halted : ((machine m budget).runFrom c 1).Halted := by
    rw [runFrom_one, h]
    rfl
  rw [(machine m budget).runFrom_eq_of_halt c (show 1 ≤ t + 1 by omega) halted,
    runFrom_one, h]
  exact ⟨rfl, by cases accept <;> simp [finish, he]⟩

/-- With remaining fuel r, the simulator halts by r+1 steps and records the
exact local classification's acceptance bit for every larger horizon. -/
theorem run_simulates {x : List Bool} {m : Table q 2} {budget : Nat}
    (fuel : Nat) {s : Config q 2} {c : Cfg 1 Bool (Control q budget) x} {r}
    (h : Represents s c r) (hr : r.val = fuel) (pad : Nat) :
    let d := (machine m budget).runFrom c (fuel + 1 + pad)
    d.Halted ∧ d.output = if classify m fuel s = .accepted then [true] else [] := by
  induction fuel generalizing s c r pad with
  | zero =>
    have hlookup := inspect_eq (m := m) h
    cases hs : inspect m s with
    | inl result =>
      have hstep := step_eq (m := m) h.state
      simp only [transition, hlookup, hs] at hstep
      simpa [classify, run, Incidence.Instrumentation.StagedStep.runErased, status, hs,
        Nat.add_comm] using run_finish h.empty hstep pad
    | inr a =>
      obtain ⟨next, stmt⟩ := a
      have hstep := step_eq (m := m) h.state
      simp [transition, hlookup, hs, hr] at hstep
      simpa [classify, run, Incidence.Instrumentation.StagedStep.runErased, status, hs,
        Nat.add_comm] using run_finish h.empty hstep pad
  | succ fuel ih =>
    have hlookup := inspect_eq (m := m) h
    cases hs : inspect m s with
    | inl result =>
      have hstep := step_eq (m := m) h.state
      simp only [transition, hlookup, hs] at hstep
      simpa [classify, run, Incidence.Instrumentation.StagedStep.runErased, next, status, hs,
        Nat.add_right_comm] using run_finish h.empty hstep (fuel + 1 + pad)
    | inr a =>
      have hd := simulate_step h (by omega) hs
      have hi := ih hd (by dsimp; omega) pad
      rw [show fuel + 1 + 1 + pad = 1 + (fuel + 1 + pad) by omega, runFrom_add, runFrom_one]
      have run_eq : run m (fuel + 1) s = run m fuel (advance s a) := by
        simp [run, Incidence.Instrumentation.StagedStep.runErased, next, hs]
      have classify_eq := congrArg (status m) run_eq
      change classify m (fuel + 1) s = classify m fuel (advance s a) at classify_eq
      simpa only [classify_eq] using hi

theorem bounded_acceptance (m : Table q 2) (x : List Bool) (fuel pad : Nat) :
    let d := (machine m fuel).runFrom ((machine m fuel).initCfg x)
      (initTime x + (fuel + 1 + pad))
    d.Halted ∧ d.output = if classify m fuel (initial (encode x)) = .accepted then [true] else [] := by
  rw [runFrom_add]
  exact run_simulates fuel (initialization_represents m x fuel) rfl pad

private theorem transition_silent (m : Table q 2) (s : Control q budget)
    (input : Option Bool) (work : Fin 1 → Option Bool)
    (live : (transition m s input work).state ≠ none) :
    (transition m s input work).output = none := by
  cases s with
  | inr phase =>
    cases phase <;> cases input <;> cases hw : work 0 <;> simp [transition, hw]
  | inl s =>
    obtain ⟨state, fuel⟩ := s
    cases h : lookup m state (decode (work 0)) with
    | inl result => simp [transition, h, finish] at live
    | inr a =>
      obtain ⟨next, stmt⟩ := a
      by_cases hf : 0 < fuel.val <;> simp [transition, h, hf, finish]

theorem live_run_silent (m : Table q 2) (x : List Bool) (budget t : Nat) :
    let d := (machine m budget).runFrom ((machine m budget).initCfg x) t
    d.state ≠ none → d.output = [] := by
  induction t with
  | zero => exact fun _ => rfl
  | succ t ih =>
    dsimp only
    rw [runFrom_succ]
    generalize hd : (machine m budget).runFrom ((machine m budget).initCfg x) t = d at *
    intro live
    cases hs : d.state with
    | none =>
      rw [step_of_halt hs, hs] at live
      exact (live rfl).elim
    | some s =>
      rw [step_eq hs] at live ⊢
      rw [Action.apply_output, transition_silent m s _ _ live, ih (by simp [hs])]
      rfl

theorem control_card (q fuel : Nat) :
    Fintype.card (Control q fuel) = (q + 1) * (fuel + 1) + 2 := by
  simp [Control]


/-- A successful legal prefix is live. The next action is the first halt
when the endpoint has no successor or the prefix spends the whole budget. -/
theorem halts_after_legal (m : Table q 2) (x : List Bool) (fuel : Nat)
    {u : Config q 2} {events : List Packet}
    (path : Legal m (initial (encode x)) events u) (bound : events.length ≤ fuel)
    (complete : (next m u).isSome = false ∨ events.length = fuel) :
    (machine m fuel).HaltsAt ((machine m fuel).initCfg x)
      (initTime x + events.length + 1) := by
  have h := simulate_legal path (initialization_represents m x fuel) bound
  have he : Represents u
      ((machine m fuel).runFrom ((machine m fuel).initCfg x) (initTime x + events.length))
      ⟨fuel - events.length, by omega⟩ := by
    rw [runFrom_add]
    exact h
  refine ⟨?_, ?_⟩
  · rw [runFrom_succ, step_eq he.state]
    have hi := inspect_eq (m := m) he
    cases hs : inspect m u with
    | inl result =>
      simp only [transition, hi, hs, finish]
      rfl
    | inr a =>
      obtain ⟨state, stmt⟩ := a
      have spent : events.length = fuel := by simpa [next, hs] using complete
      simp only [transition, hi, hs]
      simp [spent, finish]
      rfl
  · intro t ht halted
    have stable := (machine m fuel).runFrom_eq_of_halt ((machine m fuel).initCfg x)
      (show t ≤ initTime x + events.length by omega) halted
    have state := he.state
    rw [stable, halted] at state
    cases state

/-- Initialization controls instantiate the full configuration relation. -/
theorem initialization_controls (m : Table q 2) :
    let empty := (machine m 0).runFrom ((machine m 0).initCfg []) 2
    let pair := (machine m 0).runFrom ((machine m 0).initCfg [false, true]) 6
    empty.workTapePos 0 = 0 ∧ empty.workTapes 0 0 = none ∧
      pair.workTapePos 0 = 0 ∧ pair.workTapes 0 (-1) = none ∧
      pair.workTapes 0 0 = some false ∧ pair.workTapes 0 1 = some true ∧
      pair.workTapes 0 2 = none := by
  have e := initialization_represents m [] 0
  have p := initialization_represents m [false, true] 0
  exact ⟨e.head, e.tape 0, p.head, p.tape (-1), p.tape 0, p.tape 1, p.tape 2⟩

/-- Accept by writing true at -1, revisiting it, and then reading blank beyond
the one-symbol input. False at the original head takes a reject branch. -/
def revisit : Table 8 2 :=
  #v[.active #v[none, some (8, .move .left), some (1, .move .left)],
     .active #v[some (2, .write 2), none, none],
     .active #v[none, none, some (3, .move .right)],
     .active #v[none, none, some (4, .move .left)],
     .active #v[none, none, some (5, .move .right)],
     .active #v[none, none, some (6, .move .right)],
     .active #v[some (7, .move .right), none, none],
     .accept, .reject]

theorem local_controls :
    classify revisit 7 (initial (encode [true])) = .accepted ∧
    classify revisit 6 (initial (encode [true])) = .exhausted ∧
    classify revisit 0 (initial (encode [true])) = .exhausted ∧
    classify revisit 1 (initial (encode [false])) = .rejected ∧
    classify revisit 0 (initial (encode [])) = .stuck ∧
    classify (#v[.accept] : Table 0 2) 0 (initial (encode [])) = .accepted ∧
    classify (#v[.reject] : Table 0 2) 0 (initial (encode [])) = .rejected :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Tableau

def horizon (x : List Bool) (fuel : Nat) : Nat := initTime x + (fuel + 1)

theorem tableau_acceptance (m : Table q 2) (x : List Bool) (fuel : Nat) :
    evalOutput x (gates (machine m fuel) x.length (horizon x fuel))
      (outWire 1 (Control q fuel) x.length (horizon x fuel)) =
      decide (classify m fuel (initial (encode x)) = .accepted) := by
  have bound : x.length < 2 * horizon x fuel := by unfold horizon initTime; omega
  rw [evalOutput_gates (machine m fuel) bound]
  have output := (bounded_acceptance m x fuel 0).2
  rw [show ((machine m fuel).runFrom ((machine m fuel).initCfg x) (horizon x fuel)).output =
    _ from output]
  by_cases h : classify m fuel (initial (encode x)) = .accepted <;> simp [h, OutView.ofList]

theorem tableau_accepts_iff_legal (m : Table q 2) (x : List Bool) (fuel : Nat) :
    evalOutput x (gates (machine m fuel) x.length (horizon x fuel))
      (outWire 1 (Control q fuel) x.length (horizon x fuel)) = true ↔
    ∃ t events, Legal m (initial (encode x)) events t ∧
      events.length ≤ fuel ∧ status m t = .accepted := by
  rw [tableau_acceptance, decide_eq_true_eq]
  exact accepts_iff m fuel (initial (encode x))

theorem tableau_controls :
    evalOutput [true] (gates (machine revisit 7) 1 (horizon [true] 7))
        (outWire 1 (Control 8 7) 1 (horizon [true] 7)) = true ∧
    evalOutput [true] (gates (machine revisit 6) 1 (horizon [true] 6))
        (outWire 1 (Control 8 6) 1 (horizon [true] 6)) = false ∧
    evalOutput [false] (gates (machine revisit 1) 1 (horizon [false] 1))
        (outWire 1 (Control 8 1) 1 (horizon [false] 1)) = false ∧
    evalOutput [] (gates (machine (#v[.accept] : Table 0 2) 0) 0 (horizon [] 0))
        (outWire 1 (Control 0 0) 0 (horizon [] 0)) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := tableau_acceptance revisit [true] 7
    rw [local_controls.1] at h
    exact h
  · have h := tableau_acceptance revisit [true] 6
    rw [local_controls.2.1] at h
    exact h
  · have h := tableau_acceptance revisit [false] 1
    rw [local_controls.2.2.2.1] at h
    exact h
  · have h := tableau_acceptance (#v[.accept] : Table 0 2) [] 0
    rw [local_controls.2.2.2.2.2.1] at h
    exact h

end WritableTransport

#print axioms WritableTransport.decode_symbol
#print axioms WritableTransport.symbol_decode
#print axioms WritableTransport.simulate_step
#print axioms WritableTransport.simulate_legal
#print axioms WritableTransport.initialization_represents
#print axioms WritableTransport.run_simulates
#print axioms WritableTransport.bounded_acceptance
#print axioms WritableTransport.live_run_silent
#print axioms WritableTransport.control_card
#print axioms WritableTransport.halts_after_legal
#print axioms WritableTransport.initialization_controls
#print axioms WritableTransport.local_controls
#print axioms WritableTransport.tableau_acceptance
#print axioms WritableTransport.tableau_accepts_iff_legal
#print axioms WritableTransport.tableau_controls
#print axioms Cslib.Circuits.Boolean.Tableau.evalOutput_gates
