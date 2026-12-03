import Incidence.BoundedTM0
import CslibFrontier.Computability.Circuit.Boolean.Tableau.Correct

namespace FrontierTransport

open Turing
open Turing.MultiTapeTM
open Incidence.BoundedTM0

/-- Code zero is blank. Codes one and two represent false and true. -/
def decode : Option Bool → Code 2
  | none => 0
  | some false => 1
  | some true => 2

def encode (x : List Bool) : List (Code 2) := x.map (fun b => decode (some b))

/-- Every successful table entry moves right. Terminal rows and missing entries are allowed. -/
def RightOnly (m : Table q 2) : Prop :=
  ∀ state symbol a, lookup m state symbol = .inr a → ∃ next, a = (next, .move .right)

abbrev Control (q budget : Nat) := Code q × Fin (budget + 1)

def finish (accept : Bool) : Turing.Action 0 Bool (Control q budget) :=
  ⟨0, Fin.elim0, if accept then some true else none, none⟩

def transition (m : Table q 2) (s : Control q budget) (bit : Option Bool)
    (_ : Fin 0 → Option Bool) : Turing.Action 0 Bool (Control q budget) :=
  match lookup m s.1 (decode bit) with
  | .inl result => finish (decide (result = .accepted))
  | .inr (next, .move .right) =>
    if h : 0 < s.2.val then
      ⟨.pos, Fin.elim0, none, some (next, ⟨s.2.val - 1, by omega⟩)⟩
    else finish false
  | .inr _ => finish false

def machine (m : Table q 2) (budget : Nat) : MultiTapeTM 0 Bool (Control q budget) :=
  .ofTr (0, ⟨budget, by omega⟩) (transition m)

/-- Absolute tape contents are still the initial local tape. The external position
retains a single blank at the right boundary. The output remains empty while live. -/
structure Represents {x : List Bool} {budget : Nat}
    (s : Config q 2) (c : Cfg 0 Bool (Control q budget) x) (p : Nat)
    (remaining : Fin (budget + 1)) : Prop where
  head : s.head = p
  tape : ∀ i : Int, read s i = read (initial (q := q) (encode x)) i
  state : c.state = some (s.relative.q, remaining)
  pos : c.inputPos.val = min p x.length + 1
  empty : c.output = []

private theorem read_head {x : List Bool} {budget : Nat}
    {s : Config q 2} {c : Cfg 0 Bool (Control q budget) x} {p r}
    (h : Represents s c p r) : s.relative.Tape.head = decode c.inputSymbol := by
  have hread := (h.tape p).trans (initial_read_nat (encode x) p)
  have hlocal : read s (p : Int) = s.relative.Tape.head := by
    simp [Incidence.BoundedTM0.read, h.head]
  rw [hlocal] at hread
  rw [hread]
  by_cases hp : p < x.length
  · rw [List.getI_eq_getElem (encode x) (by simpa [encode] using hp)]
    rw [inputSymbolInner p (by rw [h.pos, min_eq_left (by omega)]; omega) hp]
    simp [encode]
  · rw [List.getI_eq_default (encode x) (by simpa [encode] using Nat.le_of_not_gt hp)]
    rw [inputSymbol_eq_none_of_boundary (Or.inr (by rw [h.pos, min_eq_right (by omega)]))]
    rfl

private theorem step_eq {x : List Bool} {m : Table q 2} {budget : Nat}
    {s : Config q 2} {c : Cfg 0 Bool (Control q budget) x} {p r}
    (h : Represents s c p r) :
    (machine m budget).step c = (transition m (s.relative.q, r) c.inputSymbol c.workTapeSymbols).apply c := by
  rw [step_of_state h.state]
  simp [machine]

/-- One successful Post move at positive remaining fuel takes one external step. -/
theorem simulate_right {x : List Bool} {m : Table q 2} {budget : Nat}
    {s : Config q 2} {c : Cfg 0 Bool (Control q budget) x} {p r next}
    (h : Represents s c p r) (hr : 0 < r.val)
    (hs : inspect m s = .inr (next, .move .right)) :
    Represents (advance s (next, .move .right)) ((machine m budget).step c)
      (p + 1) ⟨r.val - 1, by omega⟩ := by
  have hlookup : lookup m s.relative.q (decode c.inputSymbol) = .inr (next, .move .right) := by
    rw [← read_head h]
    exact hs
  rw [step_eq h]
  simp only [transition, hlookup, dite_eq_left hr]
  refine ⟨?_, ?_, rfl, ?_, by simp [h.empty]⟩
  · simp [advance, h.head]
  · intro i
    change (s.relative.Tape.move .right).nth ((i : Int) - (s.head + 1)) = _
    rw [Tape.move_right_nth, show (i : Int) - (s.head + 1) + 1 = i - s.head by omega]
    exact h.tape i
  · change (moveInputPos c.inputPos .pos).val = min (p + 1) x.length + 1
    have hm := val_moveInputPos_eq c.inputPos .pos
    rw [h.pos] at hm
    simp only [SignType.cast] at hm
    omega

/-- Legal paths consume one counter unit and one external step per Post event. -/
theorem simulate_legal {x : List Bool} {m : Table q 2} (hm : RightOnly m) {budget : Nat}
    {s u : Config q 2} {events : List Packet} (path : Legal m s events u)
    {c : Cfg 0 Bool (Control q budget) x} {p r}
    (h : Represents s c p r) (bound : events.length ≤ r.val) :
    Represents u ((machine m budget).runFrom c events.length)
      (p + events.length) ⟨r.val - events.length, by omega⟩ := by
  induction path generalizing c p r with
  | nil =>
    simpa [MultiTapeTM.runFrom] using h
  | @cons action s t u events hs dest rest ih =>
    obtain ⟨nextState, he⟩ := hm _ _ _ hs
    cases dest
    cases he
    have hlen : _ + 1 ≤ r.val := bound
    have hd := simulate_right h (m := m) (by omega) hs
    have hi := ih hd (by dsimp; omega)
    simp only [List.length_cons]
    have run_eq : (machine m budget).runFrom c (events.length + 1) =
        (machine m budget).runFrom ((machine m budget).step c) events.length := by
      rw [Nat.add_comm _ 1, runFrom_add, runFrom_one]
    rw [run_eq]
    have hp : p + 1 + events.length = p + (events.length + 1) := by omega
    have hr : (⟨r.val - 1 - events.length, by omega⟩ : Fin (budget + 1)) =
        ⟨r.val - (events.length + 1), by omega⟩ := Fin.ext (by dsimp; omega)
    simpa only [hp, hr] using hi

private theorem run_finish {x : List Bool} {m : Table q 2} {budget : Nat}
    {c : Cfg 0 Bool (Control q budget) x} {accept : Bool}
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
theorem run_simulates {x : List Bool} {m : Table q 2} (hm : RightOnly m) {budget : Nat}
    (fuel : Nat) {s : Config q 2} {c : Cfg 0 Bool (Control q budget) x} {p r}
    (h : Represents s c p r) (hr : r.val = fuel) (pad : Nat) :
    let d := (machine m budget).runFrom c (fuel + 1 + pad)
    d.Halted ∧ d.output = if classify m fuel s = .accepted then [true] else [] := by
  induction fuel generalizing s c p r pad with
  | zero =>
    have hlookup : lookup m s.relative.q (decode c.inputSymbol) = inspect m s := by
      rw [← read_head h]
      rfl
    cases hs : inspect m s with
    | inl result =>
      have hstep := step_eq (m := m) h
      simp only [transition, hlookup, hs] at hstep
      simpa [classify, run, Incidence.Instrumentation.StagedStep.runErased, status, hs,
        Nat.add_comm] using run_finish h.empty hstep pad
    | inr a =>
      obtain ⟨next, rfl⟩ := hm _ _ a hs
      have hstep := step_eq (m := m) h
      simp [transition, hlookup, hs, hr] at hstep
      simpa [classify, run, Incidence.Instrumentation.StagedStep.runErased, status, hs,
        Nat.add_comm] using run_finish h.empty hstep pad
  | succ fuel ih =>
    have hlookup : lookup m s.relative.q (decode c.inputSymbol) = inspect m s := by
      rw [← read_head h]
      rfl
    cases hs : inspect m s with
    | inl result =>
      have hstep := step_eq (m := m) h
      simp only [transition, hlookup, hs] at hstep
      simpa [classify, run, Incidence.Instrumentation.StagedStep.runErased, next, status, hs,
        Nat.add_right_comm] using run_finish h.empty hstep (fuel + 1 + pad)
    | inr a =>
      obtain ⟨nextState, rfl⟩ := hm _ _ a hs
      have hd := simulate_right h (m := m) (by omega) hs
      have hi := ih hd (by dsimp; omega) pad
      rw [show fuel + 1 + 1 + pad = 1 + (fuel + 1 + pad) by omega, runFrom_add, runFrom_one]
      have run_eq : run m (fuel + 1) s = run m fuel (advance s (nextState, .move .right)) := by
        simp [run, Incidence.Instrumentation.StagedStep.runErased, next, hs]
      have classify_eq := congrArg (status m) run_eq
      change classify m (fuel + 1) s = classify m fuel (advance s (nextState, .move .right)) at classify_eq
      simpa only [classify_eq] using hi

theorem initial_represents (m : Table q 2) (x : List Bool) (budget : Nat) :
    Represents (initial (q := q) (encode x)) ((machine m budget).initCfg x)
      0 ⟨budget, by omega⟩ :=
  ⟨rfl, fun _ => rfl, rfl, by simp [machine, MultiTapeNTM.initCfg, Cfg.init], rfl⟩

/-- A complete legal prefix is followed by exactly one halting action, including
when the prefix is empty or uses all the available fuel. -/
theorem halts_after_legal (m : Table q 2) (hm : RightOnly m) (x : List Bool) (fuel : Nat)
    {u : Config q 2} {events : List Packet}
    (path : Legal m (initial (encode x)) events u) (bound : events.length ≤ fuel)
    (complete : (next m u).isSome = false ∨ events.length = fuel) :
    (machine m fuel).HaltsAt ((machine m fuel).initCfg x) (events.length + 1) := by
  have live := simulate_legal hm path (initial_represents m x fuel) bound
  refine ⟨?_, ?_⟩
  · rw [runFrom_succ, step_eq live]
    have ins : lookup m u.relative.q
        (decode ((machine m fuel).runFrom ((machine m fuel).initCfg x) events.length).inputSymbol) =
        inspect m u := by
      rw [← read_head live]
      rfl
    cases hs : inspect m u with
    | inl result =>
      simp only [transition, ins, hs, finish]
      rfl
    | inr a =>
      obtain ⟨nextState, rfl⟩ := hm _ _ a hs
      have spent : events.length = fuel := by
        simpa [next, hs] using complete
      simp only [transition, ins, hs]
      simp [spent, finish]
      rfl
  · intro t ht halted
    have stable := (machine m fuel).runFrom_eq_of_halt ((machine m fuel).initCfg x)
      (show t ≤ events.length by omega) halted
    have state := live.state
    rw [stable, halted] at state
    cases state

theorem bounded_acceptance (m : Table q 2) (hm : RightOnly m) (x : List Bool)
    (fuel pad : Nat) :
    let d := (machine m fuel).runFrom ((machine m fuel).initCfg x) (fuel + 1 + pad)
    d.Halted ∧ d.output = if classify m fuel (initial (encode x)) = .accepted then [true] else [] :=
  run_simulates hm fuel (initial_represents m x fuel) rfl pad

/-- An action that leaves the simulator live emits nothing. -/
private theorem transition_silent (m : Table q 2) (s : Control q budget) (b : Option Bool)
    (work : Fin 0 → Option Bool) (h : (transition m s b work).state ≠ none) :
    (transition m s b work).output = none := by
  unfold transition at *
  split <;> simp_all [finish]
  split <;> simp_all

theorem live_run_silent (m : Table q 2) (x : List Bool) (budget t : Nat) :
    let d := (machine m budget).runFrom ((machine m budget).initCfg x) t
    d.state ≠ none → d.output = [] := by
  induction t with
  | zero =>
    dsimp only
    intro _
    rfl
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
      rw [step_of_state hs] at live ⊢
      simp only [machine, tr_ofTr] at live ⊢
      rw [Action.apply_output, transition_silent m s _ _ live, ih (by simp [hs])]
      rfl

/-- The output view alone cannot distinguish a live state from halted acceptance. -/
def earlyWriter : MultiTapeTM 0 Bool Unit :=
  .ofTr () (fun _ _ _ => ⟨0, Fin.elim0, some true, some ()⟩)

theorem live_output_control :
    let d := earlyWriter.runFrom (earlyWriter.initCfg []) 1
    d.output = [true] ∧ ¬d.Halted := by
  rw [runFrom_one, step_of_state (q := ()) (by rfl)]
  simp [earlyWriter, Action.apply, Cfg.init, MultiTapeNTM.initCfg]

end FrontierTransport

namespace FrontierTransport

open Turing
open Turing.MultiTapeTM
open Incidence.BoundedTM0
open Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Tableau

/-- Padding is performed after the fuel-aware simulator has halted. -/
def horizon (x : List Bool) (fuel : Nat) : Nat := fuel + 1 + x.length

theorem tableau_acceptance (m : Table q 2) (hm : RightOnly m) (x : List Bool) (fuel : Nat) :
    evalOutput x (gates (machine m fuel) x.length (horizon x fuel))
      (outWire 0 (Control q fuel) x.length (horizon x fuel)) =
      decide (classify m fuel (initial (encode x)) = .accepted) := by
  have bound : x.length < 2 * horizon x fuel := by unfold horizon; omega
  rw [evalOutput_gates (machine m fuel) bound]
  have output := (bounded_acceptance m hm x fuel x.length).2
  rw [show ((machine m fuel).runFrom ((machine m fuel).initCfg x) (horizon x fuel)).output =
    _ from output]
  by_cases h : classify m fuel (initial (encode x)) = .accepted <;> simp [h, OutView.ofList]

/-- The positive output wire has exactly the local bounded legal-trace witnesses. -/
theorem tableau_accepts_iff_legal (m : Table q 2) (hm : RightOnly m) (x : List Bool)
    (fuel : Nat) :
    evalOutput x (gates (machine m fuel) x.length (horizon x fuel))
      (outWire 0 (Control q fuel) x.length (horizon x fuel)) = true ↔
    ∃ t events, Legal m (initial (encode x)) events t ∧
      events.length ≤ fuel ∧ status m t = .accepted := by
  rw [tableau_acceptance m hm x fuel, decide_eq_true_eq]
  exact accepts_iff m fuel (initial (encode x))

/-- A genuine one-step run that exposes a positive tableau output while live. -/
theorem tableau_live_output_control :
    evalOutput [] (gates earlyWriter 0 1) (outWire 0 Unit 0 1) = true ∧
    ¬(earlyWriter.runFrom (earlyWriter.initCfg []) 1).Halted := by
  refine ⟨?_, live_output_control.2⟩
  have output := evalOutput_gates earlyWriter (x := []) (T := 1) (by decide)
  rw [live_output_control.1] at output
  exact output

/-- A finite control with all four local outcomes across inputs and budgets. -/
def firstBit : Table 2 2 :=
  #v[.active #v[none, some (2, .move .right), some (1, .move .right)], .accept, .reject]

theorem firstBit_rightOnly : RightOnly firstBit := by
  intro state symbol a h
  fin_cases state <;> fin_cases symbol <;>
    simp [firstBit, lookup] at h <;> exact ⟨_, h.symm⟩

theorem local_controls :
    classify firstBit 0 (initial (encode [true])) = .exhausted ∧
    classify firstBit 1 (initial (encode [true])) = .accepted ∧
    classify firstBit 3 (initial (encode [true])) = .accepted ∧
    classify firstBit 1 (initial (encode [false])) = .rejected ∧
    classify firstBit 0 (initial (encode [])) = .stuck :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem firstBit_tableau_exact :
    evalOutput [true] (gates (machine firstBit 1) 1 (horizon [true] 1))
      (outWire 0 (Control 2 1) 1 (horizon [true] 1)) = true := by
  have output := tableau_acceptance firstBit firstBit_rightOnly [true] 1
  rw [local_controls.2.1] at output
  exact output

theorem firstBit_tableau_insufficient :
    evalOutput [true] (gates (machine firstBit 0) 1 (horizon [true] 0))
      (outWire 0 (Control 2 0) 1 (horizon [true] 0)) = false := by
  have output := tableau_acceptance firstBit firstBit_rightOnly [true] 0
  rw [local_controls.1] at output
  exact output

theorem firstBit_tableau_empty :
    evalOutput [] (gates (machine firstBit 0) 0 (horizon [] 0))
      (outWire 0 (Control 2 0) 0 (horizon [] 0)) = false := by
  have output := tableau_acceptance firstBit firstBit_rightOnly [] 0
  rw [local_controls.2.2.2.2] at output
  exact output

end FrontierTransport

#print axioms FrontierTransport.simulate_right
#print axioms FrontierTransport.simulate_legal
#print axioms FrontierTransport.run_simulates
#print axioms FrontierTransport.halts_after_legal
#print axioms FrontierTransport.initial_represents
#print axioms FrontierTransport.bounded_acceptance
#print axioms FrontierTransport.live_run_silent
#print axioms FrontierTransport.live_output_control
#print axioms FrontierTransport.tableau_acceptance
#print axioms FrontierTransport.tableau_accepts_iff_legal
#print axioms FrontierTransport.tableau_live_output_control
#print axioms FrontierTransport.firstBit_rightOnly
#print axioms FrontierTransport.local_controls
#print axioms FrontierTransport.firstBit_tableau_exact
#print axioms FrontierTransport.firstBit_tableau_insufficient
#print axioms FrontierTransport.firstBit_tableau_empty
#print axioms Cslib.Circuits.Boolean.Tableau.evalOutput_gates
