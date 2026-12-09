module

public import CRT.Machines.NativePost.Net
public import CRT.Machines.TM0.Core
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Ring.Int.Defs

@[expose] public section

namespace NativePost

open Incidence.BoundedTM0
open Turing

abbrev Symbol := Code 2
abbrev Cell (q w : Nat) := (Code q ⊕ Fin w) ⊕ (Fin w × Symbol)
abbrev Situation (q : Nat) := Code q × Symbol

def cellIndex (q w : Nat) : Cell q w ≃ Fin ((q + 1 + w) + w * 3) :=
  ((Equiv.sumCongr finSumFinEquiv finProdFinEquiv).trans finSumFinEquiv)

abbrev stateBit (p : Code q) : Cell q w := .inl (.inl p)
abbrev headBit (i : Fin w) : Cell q w := .inl (.inr i)
abbrev symbolBit (i : Fin w) (a : Symbol) : Cell q w := .inr (i, a)

def coord (lo : Int) (i : Fin w) : Int := lo + i.val

/-- A represented configuration has its head inside the window.
Every named bit is the one-hot encoding of its actual feature. -/
structure Represents (lo : Int) (s : Config q 2) (bits : Cell q w → Bool) : Prop where
  inside : lo ≤ s.head ∧ s.head < lo + w
  state (p : Code q) : bits (stateBit p) = decide (s.relative.q = p)
  head (i : Fin w) : bits (headBit i) = decide (s.head = coord lo i)
  symbol (i : Fin w) (a : Symbol) : bits (symbolBit i a) = decide (read s (coord lo i) = a)

def cellAt (lo i : Int) : Option (Fin w) :=
  if h : lo ≤ i ∧ i < lo + w then some ⟨(i - lo).toNat, by omega⟩ else none

theorem coord_cellAt {lo i : Int} (h : lo ≤ i ∧ i < lo + (w : Nat)) :
    ∃ j : Fin w, cellAt lo i = some j ∧ coord lo j = i := by
  refine ⟨⟨(i - lo).toNat, by omega⟩, ?_, ?_⟩
  · simp [cellAt, h]
  · simp only [coord]
    omega

@[simp] theorem coord_injective (lo : Int) (i j : Fin w) :
    coord lo i = coord lo j ↔ i = j := by
  simp [coord, Fin.ext_iff]

theorem Represents.head_unique {s : Config q 2} {bits : Cell q w → Bool}
    (h : Represents lo s bits) : ∃! i, bits (headBit i) = true := by
  obtain ⟨i, _, hi⟩ := coord_cellAt (w := w) h.inside
  refine ⟨i, by simp [h.head, hi], ?_⟩
  intro j hj
  have he : s.head = coord lo j := by simpa [h.head] using hj
  exact (coord_injective lo j i).mp (he.symm.trans hi.symm)

def scanExpr (a : Symbol) : Expr (Cell q w) :=
  Expr.any ((List.finRange w).map fun i => .and (.ref (headBit i)) (.ref (symbolBit i a)))

theorem scan_correct {s : Config q 2} {bits : Cell q w → Bool}
    (h : Represents lo s bits) (a : Symbol) :
    (scanExpr a).eval bits = decide (read s s.head = a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [scanExpr, Expr.eval_any, List.any_eq_true, List.mem_map, List.mem_finRange,
    true_and, exists_exists_eq_and, Expr.eval, h.head, h.symbol, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, ha⟩
    rwa [hi]
  · intro ha
    obtain ⟨i, _, hi⟩ := coord_cellAt (w := w) h.inside
    exact ⟨i, hi.symm, by simpa [hi] using ha⟩

/-- An output index names the destination, motion, new symbol or status of the selected row. -/
abbrev Signal (q : Nat) := (Code q ⊕ (Fin 3 ⊕ Symbol)) ⊕ Fin 4

def signalIndex (q : Nat) : Signal q ≃ Fin (((q + 1) + (3 + 3)) + 4) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv

abbrev destBit (p : Code q) : Signal q := .inl (.inl p)
abbrev motionBit (d : Fin 3) : Signal q := .inl (.inr (.inl d))
abbrev writeBit (a : Symbol) : Signal q := .inl (.inr (.inr a))
abbrev statusBit (tag : Fin 4) : Signal q := .inr tag

def statusIndex : Status → Fin 4
  | .accepted => 0
  | .rejected => 1
  | .stuck => 2
  | .exhausted => 3

def signalValue (s : Code q) (r : Status ⊕ Action q 2) : Signal q → Bool
  | .inl (.inl dest) =>
    match r with
    | .inl _ => decide (s = dest)
    | .inr (p, _) => decide (p = dest)
  | .inl (.inr (.inl d)) =>
    match r with
    | .inr (_, .move .left) => decide (d = 0)
    | .inr (_, .move .right) => decide (d = 1)
    | .inr (_, .write _) => decide (d = 2)
    | _ => false
  | .inl (.inr (.inr a)) =>
    match r with
    | .inr (_, .write b) => decide (b = a)
    | _ => false
  | .inr tag =>
    match r with
    | .inl status => decide (statusIndex status = tag)
    | .inr _ => decide (statusIndex .exhausted = tag)

def selectorExpr (site : Situation q) : Expr (Cell q w ⊕ Symbol) :=
  .and (.ref (.inl (stateBit site.1))) (.ref (.inr site.2))

def signalExpr (m : Table q 2) (sig : Signal q) : Expr (Situation q) :=
  Expr.any (((List.finRange ((q + 1) * 3)).map (finProdFinEquiv.symm)).filterMap
    fun p => if signalValue p.1 (lookup m p.1 p.2) sig then some (.ref p) else none)

theorem signal_correct (m : Table q 2) (sig : Signal q) (p : Situation q)
    (selected : Situation q → Bool) (h : ∀ v, selected v = decide (p = v)) :
    (signalExpr m sig).eval selected = signalValue p.1 (lookup m p.1 p.2) sig := by
  apply Bool.eq_iff_iff.mpr
  simp only [signalExpr, Expr.eval_any, List.any_eq_true, List.mem_filterMap]
  constructor
  · rintro ⟨_, ⟨v, _, hv⟩, he⟩
    split at hv
    · next hv' =>
      cases hv
      have : p = v := by simpa [Expr.eval, h] using he
      simpa [this] using hv'
    · contradiction
  · intro hp
    refine ⟨.ref p, ⟨p, ?_, by simp [hp]⟩, by simp [Expr.eval, h]⟩
    exact List.mem_map.mpr ⟨finProdFinEquiv p, List.mem_finRange _, finProdFinEquiv.symm_apply_apply p⟩

/-- Missing neighbor references are false. Legal steps require the destination
to remain in the window. -/
def neighbor (lo i : Int) : Expr (Cell q w ⊕ Signal q) :=
  match cellAt (w := w) lo i with
  | none => .const false
  | some j => .ref (.inl (headBit j))

theorem neighbor_correct {s : Config q 2} {bits : Cell q w → Bool}
    (h : Represents lo s bits) (sig : Signal q → Bool) (i : Int) :
    (neighbor lo i).eval (Sum.elim bits sig) = decide (s.head = i) := by
  by_cases hi : lo ≤ i ∧ i < lo + w
  · obtain ⟨j, hj, he⟩ := coord_cellAt (w := w) hi
    simp [neighbor, hj, Expr.eval, h.head, he]
  · have hn : s.head ≠ i := fun e => hi (e ▸ h.inside)
    simp [neighbor, cellAt, hi, Expr.eval, hn]

def updateExpr (lo : Int) : Cell q w → Expr (Cell q w ⊕ Signal q)
  | .inl (.inl p) => .ref (.inr (destBit p))
  | .inl (.inr i) =>
    let left := Expr.ref (.inr (motionBit 0))
    let right := Expr.ref (.inr (motionBit 1))
    .or (.and left (neighbor lo (coord lo i + 1)))
      (.or (.and right (neighbor lo (coord lo i - 1)))
        (.and (.not (.or left right)) (.ref (.inl (headBit i)))))
  | .inr (i, a) =>
    let atHead := Expr.ref (.inl (headBit i))
    let writes := Expr.ref (.inr (motionBit 2))
    .or (.and atHead (.ref (.inr (writeBit a))))
      (.and (.not (.and atHead writes)) (.ref (.inl (symbolBit i a))))

/-- Status inspection is separate from movement and may be used at cutoff. -/
def decode (N : Net m) (cells : Cell q w → Fin N.rows.size) (table : Table q 2) :
    N.Block (((q + 1) + (3 + 3)) + 4) :=
  let S := N.batch cells 3 scanExpr
  let T := S.net.batch (Sum.elim (fun v => S.keep (cells v)) S.output)
    ((q + 1) * 3) (selectorExpr ∘ finProdFinEquiv.symm)
  let U := T.net.batch (T.output ∘ finProdFinEquiv)
    (((q + 1) + (3 + 3)) + 4) (signalExpr table ∘ (signalIndex q).symm)
  ⟨U.net, Net.prefix_trans (Net.prefix_trans S.extension T.extension) U.extension, U.output⟩

theorem read_head (s : Config q 2) : read s s.head = s.relative.Tape.head := by
  change s.relative.Tape.nth (s.head - s.head) = _
  rw [Int.sub_self]
  rfl

theorem decode_correct (N : Net m) (cells : Cell q w → Fin N.rows.size) (table : Table q 2)
    (x : Fin m → Bool) (s : Config q 2) (h : Represents lo s (fun c => N.eval x (cells c)))
    (sig : Signal q) :
    (decode N cells table).values x (signalIndex q sig) =
      signalValue s.relative.q (inspect table s) sig := by
  let S := N.batch cells 3 scanExpr
  let T := S.net.batch (Sum.elim (fun v => S.keep (cells v)) S.output)
    ((q + 1) * 3) (selectorExpr ∘ finProdFinEquiv.symm)
  change (T.net.batch (T.output ∘ finProdFinEquiv)
    (((q + 1) + (3 + 3)) + 4) (signalExpr table ∘ (signalIndex q).symm)).values
      x (signalIndex q sig) = _
  rw [Net.batch_values]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [← show lookup table s.relative.q (read s s.head) = inspect table s by simp [inspect, read_head]]
  apply signal_correct _ _ (s.relative.q, read s s.head)
  intro v
  change T.values x (finProdFinEquiv v) = _
  rw [Net.batch_values]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, selectorExpr, Expr.eval,
    Sum.elim_inl, Sum.elim_inr, Net.Block.eval_keep, h.state]
  change (_ && S.values x v.2) = _
  rw [Net.batch_values, scan_correct h]
  cases v
  simp [Prod.mk.injEq]

def step (N : Net m) (cells : Cell q w → Fin N.rows.size) (table : Table q 2) (lo : Int) :
    N.Block ((q + 1 + w) + w * 3) :=
  let D := decode N cells table
  let U := D.net.batch (Sum.elim (fun c => D.keep (cells c)) (D.output ∘ signalIndex q))
    ((q + 1 + w) + w * 3) (updateExpr lo ∘ (cellIndex q w).symm)
  ⟨U.net, Net.prefix_trans D.extension U.extension, U.output⟩

theorem step_values (N : Net m) (cells : Cell q w → Fin N.rows.size) (table : Table q 2)
    (x : Fin m → Bool) (s : Config q 2) (h : Represents lo s (fun c => N.eval x (cells c)))
    (c : Cell q w) :
    (step N cells table lo).values x (cellIndex q w c) =
      (updateExpr lo c).eval (Sum.elim (fun c => N.eval x (cells c))
        (signalValue s.relative.q (inspect table s))) := by
  let D := decode N cells table
  change (D.net.batch (Sum.elim (fun c => D.keep (cells c)) (D.output ∘ signalIndex q))
    _ (updateExpr lo ∘ (cellIndex q w).symm)).values x _ = _
  rw [Net.batch_values]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  congr 1
  funext t
  cases t with
  | inl c => exact D.eval_keep x (cells c)
  | inr sig => exact decode_correct N cells table x s h sig


def microstep (m : Table q 2) (s : Config q 2) : Config q 2 :=
  (next m s).getD s

theorem update_correct {s : Config q 2} {bits : Cell q w → Bool}
    (h : Represents lo s bits) (m : Table q 2)
    (bound : lo ≤ (microstep m s).head ∧ (microstep m s).head < lo + w) :
    Represents lo (microstep m s)
      (fun c => (updateExpr lo c).eval (Sum.elim bits (signalValue s.relative.q (inspect m s)))) := by
  refine ⟨bound, ?_, ?_, ?_⟩
  · intro p
    cases hs : inspect m s with
    | inl tag => simp [microstep, next, hs, updateExpr, Expr.eval, signalValue]
    | inr a =>
      obtain ⟨p', stmt⟩ := a
      cases stmt with
      | write b => simp [microstep, next, hs, advance, updateExpr, Expr.eval, signalValue]
      | move d => cases d <;>
          simp [microstep, next, hs, advance, updateExpr, Expr.eval, signalValue]
  · intro i
    simp only [updateExpr, Expr.eval, Sum.elim_inr, Sum.elim_inl, neighbor_correct h, h.head]
    cases hs : inspect m s with
    | inl tag => simp [microstep, next, hs, signalValue]
    | inr a =>
      obtain ⟨p', stmt⟩ := a
      cases stmt with
      | write b => simp [microstep, next, hs, advance, signalValue]
      | move d =>
        cases d
        · simp [microstep, next, hs, advance, signalValue, decide_eq_decide]
          omega
        · simp [microstep, next, hs, advance, signalValue, decide_eq_decide]
          omega
  · intro i a
    simp only [updateExpr, Expr.eval, Sum.elim_inr, Sum.elim_inl, h.head, h.symbol]
    cases hs : inspect m s with
    | inl tag => simp [microstep, next, hs, signalValue]
    | inr action =>
      obtain ⟨p, stmt⟩ := action
      cases stmt with
      | write b =>
        by_cases hi : s.head = coord lo i
        · simp [microstep, next, hs, advance, signalValue, hi, Incidence.BoundedTM0.read, Tape.write]
        · have hn : coord lo i - s.head ≠ 0 := by omega
          simp [microstep, next, hs, advance, signalValue, hi, Incidence.BoundedTM0.read, hn]
          rfl
      | move d =>
        have frame : read (advance s (p, .move d)) (coord lo i) = read s (coord lo i) := by
          cases d
          · simp only [Incidence.BoundedTM0.read, advance, Tape.move_left_nth]
            congr 1
            omega
          · simp only [Incidence.BoundedTM0.read, advance, Tape.move_right_nth]
            congr 1
            omega
        cases d <;> simp [microstep, next, hs, signalValue, frame]

/-- Evaluating the actual appended rows gives the next encoded configuration. -/
theorem step_refines (N : Net m) (cells : Cell q w → Fin N.rows.size) (table : Table q 2)
    (x : Fin m → Bool) (s : Config q 2) (h : Represents lo s (fun c => N.eval x (cells c)))
    (bound : lo ≤ (microstep table s).head ∧ (microstep table s).head < lo + w) :
    Represents lo (microstep table s) (fun c => (step N cells table lo).values x (cellIndex q w c)) := by
  simpa only [step_values N cells table x s h] using update_correct h table bound

theorem decode_status (N : Net m) (cells : Cell q w → Fin N.rows.size) (table : Table q 2)
    (x : Fin m → Bool) (s : Config q 2) (h : Represents lo s (fun c => N.eval x (cells c)))
    (tag : Fin 4) :
    (decode N cells table).values x (signalIndex q (statusBit tag)) =
      decide (statusIndex (status table s) = tag) := by
  rw [decode_correct N cells table x s h]
  cases hs : inspect table s <;> simp [status, hs, signalValue]

#print axioms Net.batch
#print axioms Net.batch_values
#print axioms step
#print axioms Represents.head_unique
#print axioms step_refines
#print axioms decode_status

end NativePost
