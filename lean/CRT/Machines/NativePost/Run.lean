module

public import CRT.Machines.NativePost.Layer
public import CRT.Machines.TM0.Trace
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.FinCases

@[expose] public section

namespace NativePost

open Incidence.BoundedTM0 Incidence.BooleanCircuit
open Incidence.Instrumentation

def width (n f : Nat) : Nat := max 1 n + 2 * f

def lower (f : Nat) : Int := -(f : Int)

def wordSymbol (b : Bool) : Symbol := if b then 2 else 1

def word (x : Fin n → Bool) : List Symbol := List.ofFn (wordSymbol ∘ x)

/-- The trailing false row keeps the net nonempty for the empty word. -/
def inputNet (n : Nat) : Net n where
  rows := Array.ofFn fun i : Fin (n + 1) =>
    if h : i.val < n then .input ⟨i.val, h⟩ else .constant false
  positive := by simp
  earlier i j h := by
    simp only [Fin.getElem_fin, Array.getElem_ofFn] at h
    split at h <;> simp [Node.operands] at h

def inputWire (i : Fin n) : Fin (inputNet n).rows.size :=
  ⟨i.val, by simp [inputNet]⟩

@[simp] theorem input_eval (x : Fin n → Bool) (i : Fin n) :
    (inputNet n).eval x (inputWire i) = x i := by
  rw [(inputNet n).eval_row x (inputWire i)]
  simp [inputNet, inputWire, Node.eval, i.isLt]

/-- A standalone layer exposes every one-hot configuration coordinate as a
declared input. Named outputs stay in the same appended net. -/
def standaloneLayer (m : Table q 2) (w : Nat) (lo : Int) :
    (inputNet ((q + 1 + w) + w * 3)).Block ((q + 1 + w) + w * 3) :=
  step (inputNet _) (inputWire ∘ cellIndex q w) m lo

theorem standalone_refines (m : Table q 2) (s : Config q 2) (x : Cell q w → Bool)
    (h : Represents lo s x)
    (bound : lo ≤ (microstep m s).head ∧ (microstep m s).head < lo + w) :
    Represents lo (microstep m s)
      (fun c => (standaloneLayer m w lo).values (x ∘ (cellIndex q w).symm) (cellIndex q w c)) := by
  apply step_refines _ _ _ _ _ ?_ bound
  have eq : (fun c => (inputNet _).eval (x ∘ (cellIndex q w).symm)
      ((inputWire ∘ cellIndex q w) c)) = x := by
    funext c
    simp [Function.comp_apply]
  rwa [eq]

def initExpr (lo : Int) (n : Nat) : Cell q w → Expr (Fin n)
  | .inl (.inl p) => .const (decide ((0 : Code q) = p))
  | .inl (.inr i) => .const (decide ((0 : Int) = coord lo i))
  | .inr (i, a) =>
    match cellAt (w := n) 0 (coord lo i) with
    | none => .const (decide ((0 : Symbol) = a))
    | some j => if a = 1 then .not (.ref j) else if a = 2 then .ref j else .const false

theorem initial_read_word (x : Fin n → Bool) (i : Int) :
    read (initial (q := q) (word x)) i =
      ((cellAt (w := n) 0 i).map (wordSymbol ∘ x)).getD 0 := by
  cases i with
  | ofNat k =>
    change read (initial (q := q) (word x)) (k : Int) = _
    rw [initial_read_nat]
    by_cases h : k < n
    ·
      rw [List.getI_eq_getElem (word x) (by simpa [word] using h)]
      simp [word, cellAt, h]
    ·
      rw [List.getI_eq_default (word x) (by simpa [word] using (Nat.le_of_not_gt h))]
      simp [cellAt, h]
  | negSucc k =>
    rw [initial_read_left]
    simp [cellAt]

def initBlock (n f q : Nat) : (inputNet n).Block ((q + 1 + width n f) + width n f * 3) :=
  (inputNet n).batch inputWire _ (initExpr (lower f) n ∘ (cellIndex q (width n f)).symm)

/-- All named wires belong to one stored graph. -/
structure Frame (n q w : Nat) where
  net : Net n
  cells : Cell q w → Fin net.rows.size

def initFrame (n f q : Nat) : Frame n q (width n f) :=
  let I := initBlock n f q
  ⟨I.net, I.output ∘ cellIndex q (width n f)⟩

def Frame.bits (F : Frame n q w) (x : Fin n → Bool) (c : Cell q w) : Bool :=
  F.net.eval x (F.cells c)

theorem init_refines (x : Fin n → Bool) (q f : Nat) :
    Represents (lower f) (initial (q := q) (word x)) ((initFrame n f q).bits x) := by
  have he (c : Cell q (width n f)) :
      (initFrame n f q).bits x c = (initExpr (lower f) n c).eval x := by
    change (initBlock n f q).values x (cellIndex q (width n f) c) = _
    simp [initBlock]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (-(f : Int)) ≤ 0 ∧ (0 : Int) < -(f : Int) + width n f
    have hp : (1 : Int) ≤ ((max 1 n : Nat) : Int) := by exact_mod_cast Nat.le_max_left 1 n
    simp only [width, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    omega
  · intro p
    rw [he]
    rfl
  · intro i
    rw [he]
    rfl
  · intro i a
    rw [he, initial_read_word]
    cases hc : cellAt (w := n) 0 (coord (lower f) i) with
    | none => simp [initExpr, hc, Expr.eval]
    | some j =>
      fin_cases a <;> cases hx : x j <;>
        simp [initExpr, hc, wordSymbol, Expr.eval, hx]

def Frame.advance (F : Frame n q w) (m : Table q 2) (lo : Int) : Frame n q w :=
  let S := step F.net F.cells m lo
  ⟨S.net, S.output ∘ cellIndex q w⟩

/-- The head has space for every remaining move in either direction. -/
def Room (lo : Int) (w remaining : Nat) (s : Config q 2) : Prop :=
  lo + remaining ≤ s.head ∧ s.head + remaining < lo + w

theorem room_microstep (m : Table q 2) (h : Room lo w (r + 1) s) :
    Room lo w r (microstep m s) := by
  unfold Room at *
  cases hs : inspect m s with
  | inl tag => simp only [microstep, next, hs, Option.getD_none]; omega
  | inr a =>
    simp only [microstep, next, hs, Option.getD_some]
    have hd := advance_head s a
    omega

theorem run_stuck (m : Table q 2) (s : Config q 2) (h : next m s = none) (r : Nat) :
    run m r s = s := by
  cases r <;> simp [run, StagedStep.runErased, h]

theorem run_microstep (m : Table q 2) (r : Nat) (s : Config q 2) :
    run m (r + 1) s = run m r (microstep m s) := by
  cases h : next m s with
  | none => simp [run_stuck m s h, microstep, h]
  | some t => simp [run, StagedStep.runErased, microstep, h]

def unroll (m : Table q 2) (lo : Int) : Nat → Frame n q w → Frame n q w
  | 0, F => F
  | r + 1, F => unroll m lo r (F.advance m lo)

theorem unroll_refines (m : Table q 2) (lo : Int) (r : Nat)
    (F : Frame n q w) (x : Fin n → Bool) (s : Config q 2)
    (h : Represents lo s (F.bits x)) (room : Room lo w r s) :
    Represents lo (run m r s) ((unroll m lo r F).bits x) := by
  induction r generalizing F s with
  | zero => exact h
  | succ r ih =>
    rw [run_microstep]
    have hr := room_microstep m room
    have hi : lo ≤ (microstep m s).head ∧ (microstep m s).head < lo + w := by
      unfold Room at hr
      omega
    exact ih (F.advance m lo) (microstep m s) (step_refines F.net F.cells m x s h hi) hr

def reached (m : Table q 2) (n f : Nat) : Frame n q (width n f) :=
  unroll m (lower f) f (initFrame n f q)

theorem reached_refines (m : Table q 2) (x : Fin n → Bool) (f : Nat) :
    Represents (lower f) (run m f (initial (word x))) ((reached m n f).bits x) := by
  apply unroll_refines _ _ _ _ _ _ (init_refines x q f)
  change -(f : Int) + f ≤ 0 ∧ (0 : Int) + f < -(f : Int) + width n f
  have hp : (1 : Int) ≤ ((max 1 n : Nat) : Int) := by exact_mod_cast Nat.le_max_left 1 n
  simp only [width, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  omega

def final (m : Table q 2) (n f : Nat) :=
  let F := reached m n f
  decode F.net F.cells m

def acceptanceCircuit (m : Table q 2) (n f : Nat) :
    Circuit n (final m n f).net.rows.size :=
  let D := final m n f
  D.net.circuit (D.output (signalIndex q (statusBit 0)))

theorem final_status (m : Table q 2) (x : Fin n → Bool) (f : Nat) (tag : Fin 4) :
    (final m n f).values x (signalIndex q (statusBit tag)) =
      decide (statusIndex (classify m f (initial (word x))) = tag) :=
  decode_status _ _ m x _ (reached_refines m x f) tag

theorem output_accepts (m : Table q 2) (x : Fin n → Bool) (f : Nat) :
    (acceptanceCircuit m n f).outputValue x = true ↔
      ∃ t events, Legal m (initial (word x)) events t ∧ events.length ≤ f ∧ status m t = .accepted := by
  unfold acceptanceCircuit
  rw [Net.eval_output]
  change (final m n f).values x (signalIndex q (statusBit 0)) = true ↔ _
  rw [final_status, decide_eq_true_eq, ← accepts_iff]
  cases classify m f (initial (word x)) <;> decide

#print axioms standalone_refines
#print axioms acceptanceCircuit
#print axioms reached_refines
#print axioms final_status
#print axioms output_accepts

end NativePost
