module

public import CRT.Boolean.Circuits.Core

@[expose] public section

namespace NativePost

open Incidence.BooleanCircuit

/-- Stable storage indices are also topological ranks. -/
structure Net (m : Nat) where
  rows : Array (Node (Fin m) Nat)
  positive : 0 < rows.size
  earlier (i : Fin rows.size) (j : Nat) : j ∈ rows[i].operands → j < i.val

namespace Net

def append (N : Net m) (row : Node (Fin m) Nat)
    (safe : ∀ j ∈ row.operands, j < N.rows.size) : Net m where
  rows := N.rows.push row
  positive := by simp
  earlier := by
    intro i j hj
    have hi := i.isLt
    simp only [Array.size_push] at hi
    by_cases h : i.val < N.rows.size
    · exact N.earlier ⟨i.val, h⟩ j (by simpa [Array.getElem_push, h] using hj)
    · have he : i.val = N.rows.size := by omega
      simpa [he, Array.getElem_push] using safe j (by simpa [he, Array.getElem_push] using hj)

def boundedRow (N : Net m) (i : Fin N.rows.size) : Node (Fin m) (Fin N.rows.size) :=
  match h : N.rows[i] with
  | .input k => .input k
  | .constant b => .constant b
  | .not a => .not ⟨a, (N.earlier i a (by simp [h, Node.operands])).trans i.isLt⟩
  | .and a b => .and ⟨a, (N.earlier i a (by simp [h, Node.operands])).trans i.isLt⟩
      ⟨b, (N.earlier i b (by simp [h, Node.operands])).trans i.isLt⟩
  | .or a b => .or ⟨a, (N.earlier i a (by simp [h, Node.operands])).trans i.isLt⟩
      ⟨b, (N.earlier i b (by simp [h, Node.operands])).trans i.isLt⟩

theorem boundedRow_raw (N : Net m) (i : Fin N.rows.size) :
    (N.boundedRow i).map Fin.val = N.rows[i] := by
  unfold boundedRow
  split <;> simp_all [Node.map]

theorem map_operands (r : Node I V) (f : V → W) :
    (r.map f).operands = r.operands.map f := by
  cases r <;> rfl

def circuit (N : Net m) (out : Fin N.rows.size) : Circuit m N.rows.size where
  row := N.boundedRow
  output := out
  rank := Fin.val
  rankBound := N.rows.size
  rank_lt := Fin.isLt
  earlier i j hj := by
    apply N.earlier i j
    rw [← N.boundedRow_raw i, map_operands]
    exact List.mem_map_of_mem hj

def eval (N : Net m) (x : Fin m → Bool) : Nat → Bool :=
  fun i => if h : i < N.rows.size then
    (N.circuit ⟨0, N.positive⟩).assignment x ⟨i, h⟩ else false

theorem eval_output (N : Net m) (out : Fin N.rows.size) (x : Fin m → Bool) :
    (N.circuit out).outputValue x = N.eval x out := by
  simp only [eval, out.isLt, dite_true]
  have he : (N.circuit out).Equations x ((N.circuit ⟨0, N.positive⟩).assignment x) :=
    (N.circuit ⟨0, N.positive⟩).assignment_equations x
  exact congrFun ((N.circuit out).equations_unique ((N.circuit out).assignment_equations x) he) out

theorem eval_row (N : Net m) (x : Fin m → Bool) (i : Fin N.rows.size) :
    N.eval x i = N.rows[i].eval x (N.eval x) := by
  rw [← N.boundedRow_raw]
  have he := (N.circuit ⟨0, N.positive⟩).assignment_equations x i
  change _ = (N.boundedRow i).eval x _ at he
  have hh (j : Fin N.rows.size) :
      N.eval x j = (N.circuit ⟨0, N.positive⟩).assignment x j := by
    simp [eval, j.isLt]
  rw [hh, he]
  cases N.boundedRow i <;> simp [Node.map, Node.eval, hh]

structure Prefix (N P : Net m) : Prop where
  size_le : N.rows.size ≤ P.rows.size
  row_eq (i : Nat) (h : i < N.rows.size) :
    P.rows[i]'(h.trans_le size_le) = N.rows[i]

theorem prefix_refl (N : Net m) : N.Prefix N := ⟨le_rfl, fun _ _ => rfl⟩

theorem prefix_trans {N P Q : Net m} (h : N.Prefix P) (k : P.Prefix Q) : N.Prefix Q :=
  ⟨h.1.trans k.1, fun i hi => (k.2 i (hi.trans_le h.1)).trans (h.2 i hi)⟩

theorem append_prefix (N : Net m) (row) (safe) : N.Prefix (N.append row safe) :=
  ⟨by simp [append], fun i hi => by simp [append, Array.getElem_push, hi]⟩

theorem eval_prefix {N P : Net m} (h : N.Prefix P) (x : Fin m → Bool)
    (i : Nat) (hi : i < N.rows.size) : P.eval x i = N.eval x i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [show P.eval x i = (P.rows[i]'(hi.trans_le h.1)).eval x (P.eval x) from
        P.eval_row x ⟨i, hi.trans_le h.1⟩,
      show N.eval x i = N.rows[i].eval x (N.eval x) from N.eval_row x ⟨i, hi⟩, h.2 i hi]
    apply Node.eval_congr
    intro j hj
    have hj' := N.earlier ⟨i, hi⟩ j hj
    exact ih j hj' (hj'.trans hi)

theorem eval_append (N : Net m) (r) (safe) (x : Fin m → Bool) :
    (N.append r safe).eval x N.rows.size = r.eval x (N.eval x) := by
  have hi : N.rows.size < (N.append r safe).rows.size := by simp [append]
  rw [show (N.append r safe).eval x N.rows.size =
      ((N.append r safe).rows[N.rows.size]'hi).eval x ((N.append r safe).eval x) from
      (N.append r safe).eval_row x ⟨N.rows.size, hi⟩]
  simp only [append, Array.getElem_push_eq]
  exact Node.eval_congr r x _ _ (fun j hj => eval_prefix (N.append_prefix r safe) x j (safe j hj))

end Net
end NativePost

namespace NativePost

open Incidence.BooleanCircuit

/-- Small local formulas are built over references to previously stored wires. -/
inductive Expr (V : Type)
  | ref (v : V)
  | const (b : Bool)
  | not (a : Expr V)
  | and (a b : Expr V)
  | or (a b : Expr V)
  deriving Inhabited

namespace Expr

def eval (x : V → Bool) : Expr V → Bool
  | .ref v => x v
  | .const b => b
  | .not a => !eval x a
  | .and a b => eval x a && eval x b
  | .or a b => eval x a || eval x b

def any : List (Expr V) → Expr V
  | [] => .const false
  | a :: as => .or a (any as)

@[simp] theorem eval_any (x : V → Bool) (es : List (Expr V)) :
    (any es).eval x = es.any (eval x) := by
  induction es <;> simp_all [any, eval]

/-- Number of emitted rows, including constants and excluding references. -/
def rows : Expr V → Nat
  | .ref _ => 0
  | .const _ => 1
  | .not a => a.rows + 1
  | .and a b | .or a b => a.rows + b.rows + 1

theorem any_rows_le (es : List (Expr V)) (k : Nat) (h : ∀ e ∈ es, e.rows ≤ k) :
    (any es).rows ≤ es.length * (k + 1) + 1 := by
  induction es with
  | nil => simp [any, rows]
  | cons a tail ih =>
    have ha := h a (by simp)
    have ht := ih (fun e he => h e (by simp [he]))
    simp only [any, rows, List.length_cons, Nat.succ_mul]
    omega

end Expr

namespace Net

/-- A block carries the references into its single extended graph.
The extension proof is erased during construction. -/
structure Block (N : Net m) (k : Nat) where
  net : Net m
  extension : N.Prefix net
  output : Fin k → Fin net.rows.size

variable {N : Net m}
def Block.keep (B : N.Block k) (v : Fin N.rows.size) : Fin B.net.rows.size :=
  Fin.castLE B.extension.size_le v

def Block.values (B : N.Block k) (x : Fin m → Bool) (j : Fin k) : Bool :=
  B.net.eval x (B.output j)

@[simp] theorem Block.eval_keep (B : N.Block k) (x : Fin m → Bool) (v : Fin N.rows.size) :
    B.net.eval x (B.keep v) = N.eval x v :=
  eval_prefix B.extension x v v.isLt

def Block.empty (N : Net m) : N.Block 0 := ⟨N, N.prefix_refl, Fin.elim0⟩

def Block.cons (B : N.Block 1) (C : B.net.Block k) : N.Block (k + 1) :=
  ⟨C.net, prefix_trans B.extension C.extension, fun i =>
    if h : i.val = 0 then C.keep (B.output 0)
    else C.output ⟨i.val - 1, by have := i.isLt; omega⟩⟩

@[simp] theorem Block.values_cons_zero (B : N.Block 1) (C : B.net.Block k) (x) :
    (B.cons C).values x 0 = B.values x 0 := by
  exact C.eval_keep x (B.output 0)

@[simp] theorem Block.values_cons_succ (B : N.Block 1) (C : B.net.Block k) (x) (i : Fin k) :
    (B.cons C).values x i.succ = C.values x i := by
  simp [Block.cons, Block.values]

def emit (N : Net m) (r : Node (Fin m) (Fin N.rows.size)) : N.Block 1 :=
  let raw := r.map Fin.val
  have safe : ∀ j ∈ raw.operands, j < N.rows.size := by
    intro j hj
    rw [map_operands] at hj
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hj
    exact v.isLt
  ⟨N.append raw safe, N.append_prefix raw safe, fun _ => ⟨N.rows.size, by simp [append]⟩⟩

@[simp] theorem emit_values (N : Net m) (r : Node (Fin m) (Fin N.rows.size)) (x) (i : Fin 1) :
    (N.emit r).values x i = r.eval x (fun v : Fin N.rows.size => N.eval x v) := by
  simp only [emit, Block.values]
  rw [eval_append]
  cases r <;> rfl

def single (e : Expr V) (N : Net m) (wire : V → Fin N.rows.size) : N.Block 1 :=
  match e with
  | .ref v => ⟨N, N.prefix_refl, fun _ => wire v⟩
  | .const b => N.emit (.constant b)
  | .not a =>
    let A := single a N wire
    let B := A.net.emit (.not (A.output 0))
    ⟨B.net, prefix_trans A.extension B.extension, B.output⟩
  | .and a b =>
    let A := single a N wire
    let B := single b A.net (fun v => A.keep (wire v))
    let C := B.net.emit (.and (B.keep (A.output 0)) (B.output 0))
    ⟨C.net, prefix_trans (prefix_trans A.extension B.extension) C.extension, C.output⟩
  | .or a b =>
    let A := single a N wire
    let B := single b A.net (fun v => A.keep (wire v))
    let C := B.net.emit (.or (B.keep (A.output 0)) (B.output 0))
    ⟨C.net, prefix_trans (prefix_trans A.extension B.extension) C.extension, C.output⟩

@[simp] theorem single_values (e : Expr V) (N : Net m) (wire : V → Fin N.rows.size)
    (x : Fin m → Bool) (i : Fin 1) :
    (single e N wire).values x i = e.eval (fun v => N.eval x (wire v)) := by
  induction e generalizing N i with
  | ref v => rfl
  | const b => simp [single, Expr.eval, Node.eval]
  | not a ih =>
    change ((single a N wire).net.emit _).values x i = _
    rw [emit_values]
    change (!(single a N wire).values x 0) = _
    rw [ih N wire 0]
    rfl
  | and a b ihA ihB =>
    let A := single a N wire
    let B := single b A.net (fun v => A.keep (wire v))
    change (B.net.emit (.and (B.keep (A.output 0)) (B.output 0))).values x i = _
    rw [emit_values]
    simp only [Node.eval, Expr.eval, Block.eval_keep]
    change (A.values x 0 && B.values x 0) = _
    rw [ihA, ihB]
    simp [A]
  | or a b ihA ihB =>
    let A := single a N wire
    let B := single b A.net (fun v => A.keep (wire v))
    change (B.net.emit (.or (B.keep (A.output 0)) (B.output 0))).values x i = _
    rw [emit_values]
    simp only [Node.eval, Expr.eval, Block.eval_keep]
    change (A.values x 0 || B.values x 0) = _
    rw [ihA, ihB]
    simp [A]

private def batchCore (N : Net m) (wire : V → Fin N.rows.size) :
    (k : Nat) → (Fin k → Expr V) → N.Block k
  | 0, _ => Block.empty N
  | k + 1, e =>
    let B := single (e 0) N wire
    B.cons (batchCore B.net (fun v => B.keep (wire v)) k (e ∘ Fin.succ))

private theorem batchCore_values (N : Net m) (wire : V → Fin N.rows.size)
    (k : Nat) (e : Fin k → Expr V) (x : Fin m → Bool) (i : Fin k) :
    (batchCore N wire k e).values x i = (e i).eval (fun v => N.eval x (wire v)) := by
  induction k generalizing N with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [batchCore]
    · simp [batchCore, ih]

/-- Materialize each batch boundary once, so consumers index an array instead
of repeatedly traversing a chain of output closures from earlier layers. -/
@[no_expose] def batch (N : Net m) (wire : V → Fin N.rows.size)
    (k : Nat) (e : Fin k → Expr V) : N.Block k :=
  let B := batchCore N wire k e
  let outputs := Array.ofFn B.output
  ⟨B.net, B.extension, fun i => outputs[i.val]'(by simp [outputs])⟩

@[simp] theorem batch_values (N : Net m) (wire : V → Fin N.rows.size)
    (k : Nat) (e : Fin k → Expr V) (x : Fin m → Bool) (i : Fin k) :
    (batch N wire k e).values x i = (e i).eval (fun v => N.eval x (wire v)) := by
  simp only [batch, Block.values, Array.getElem_ofFn]
  exact batchCore_values N wire k e x i

@[simp] theorem emit_size (N : Net m) (r : Node (Fin m) (Fin N.rows.size)) :
    (N.emit r).net.rows.size = N.rows.size + 1 := by simp [emit, append]

theorem single_size (e : Expr V) (N : Net m) (wire : V → Fin N.rows.size) :
    (single e N wire).net.rows.size = N.rows.size + e.rows := by
  induction e generalizing N with
  | ref v => simp [single, Expr.rows]
  | const b => simp [single, Expr.rows]
  | not a ih => simp [single, ih, Expr.rows, Nat.add_assoc]
  | and a b ihA ihB => simp [single, ihA, ihB, Expr.rows, Nat.add_assoc]
  | or a b ihA ihB => simp [single, ihA, ihB, Expr.rows, Nat.add_assoc]

private theorem batchCore_size_le (N : Net m) (wire : V → Fin N.rows.size) (k : Nat)
    (e : Fin k → Expr V) (b : Nat) (h : ∀ j, (e j).rows ≤ b) :
    (batchCore N wire k e).net.rows.size ≤ N.rows.size + k * b := by
  induction k generalizing N with
  | zero => simp [batchCore, Block.empty]
  | succ k ih =>
    let B := single (e 0) N wire
    change (batchCore B.net (fun v => B.keep (wire v)) k (e ∘ Fin.succ)).net.rows.size ≤ _
    have ht := ih B.net (fun v => B.keep (wire v)) (e ∘ Fin.succ) (fun j => h j.succ)
    have hb := single_size (e 0) N wire
    have he := h 0
    rw [Nat.succ_mul]
    change B.net.rows.size = _ at hb
    omega

theorem batch_size_le (N : Net m) (wire : V → Fin N.rows.size) (k : Nat)
    (e : Fin k → Expr V) (b : Nat) (h : ∀ j, (e j).rows ≤ b) :
    (batch N wire k e).net.rows.size ≤ N.rows.size + k * b :=
  batchCore_size_le N wire k e b h

/-- Exactly one row at each declared input coordinate. -/
structure InputPrefix (N : Net m) : Prop where
  size_le : m ≤ N.rows.size
  input_at (j : Fin N.rows.size) (i : Fin m) : N.rows[j] = .input i ↔ j.val = i.val

theorem append_inputPrefix (N : Net m) (h : N.InputPrefix) (r : Node (Fin m) Nat)
    (safe : ∀ j ∈ r.operands, j < N.rows.size) (internal : ∀ i, r ≠ .input i) :
    (N.append r safe).InputPrefix := by
  let P := N.append r safe
  have ext := N.append_prefix r safe
  refine ⟨h.size_le.trans ext.size_le, ?_⟩
  intro j i
  by_cases hj : j.val < N.rows.size
  · change P.rows[j.val]'j.isLt = _ ↔ _
    rw [ext.row_eq j.val hj]
    exact h.input_at ⟨j.val, hj⟩ i
  · have hsize : P.rows.size = N.rows.size + 1 := by simp [P, append]
    have hlt := j.isLt
    change j.val < P.rows.size at hlt
    have he : j.val = N.rows.size := by omega
    have hi := i.isLt.trans_le h.size_le
    have neq : j.val ≠ i.val := by omega
    have hpush : j.val < (N.rows.push r).size := hlt
    change (N.rows.push r)[j.val]'hpush = _ ↔ _
    rw [Array.getElem_push hpush]
    simp [hj, internal i, neq]

theorem emit_inputPrefix (N : Net m) (h : N.InputPrefix)
    (r : Node (Fin m) (Fin N.rows.size)) (internal : ∀ i, r ≠ .input i) :
    (N.emit r).net.InputPrefix := by
  have safe : ∀ j ∈ (r.map Fin.val).operands, j < N.rows.size := by
    intro j hj
    rw [map_operands] at hj
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hj
    exact v.isLt
  refine N.append_inputPrefix h _ safe ?_
  intro i hi
  cases r <;> simp_all [Node.map]

theorem single_inputPrefix (e : Expr V) (N : Net m) (h : N.InputPrefix)
    (wire : V → Fin N.rows.size) : (single e N wire).net.InputPrefix := by
  induction e generalizing N with
  | ref v => exact h
  | const b => exact N.emit_inputPrefix h _ (by intro i hi; cases hi)
  | not a ih =>
    let A := single a N wire
    exact A.net.emit_inputPrefix (ih N h wire) _ (by intro i hi; cases hi)
  | and a b ihA ihB =>
    let A := single a N wire
    let B := single b A.net (fun v => A.keep (wire v))
    exact B.net.emit_inputPrefix (ihB A.net (ihA N h wire) _) _ (by intro i hi; cases hi)
  | or a b ihA ihB =>
    let A := single a N wire
    let B := single b A.net (fun v => A.keep (wire v))
    exact B.net.emit_inputPrefix (ihB A.net (ihA N h wire) _) _ (by intro i hi; cases hi)

theorem batch_inputPrefix (N : Net m) (h : N.InputPrefix) (wire : V → Fin N.rows.size)
    (k : Nat) (e : Fin k → Expr V) : (batch N wire k e).net.InputPrefix := by
  change (batchCore N wire k e).net.InputPrefix
  induction k generalizing N with
  | zero => exact h
  | succ k ih =>
    let B := single (e 0) N wire
    exact ih B.net (single_inputPrefix (e 0) N h wire) _ _

/-- Lower one expression, counting wire lookup depth and charging
each append enough to copy the entire preceding row array. -/
def lower (e : Expr V) (N : Net m) (wire : V → Fin N.rows.size) (depth : Nat) :
    N.Block 1 × Nat :=
  match e with
  | .ref v =>
    let index := wire v
    (⟨N, N.prefix_refl, fun _ => index⟩, depth + 2)
  | .const b => (N.emit (.constant b), N.rows.size + 8)
  | .not a =>
    let (A, cost) := lower a N wire depth
    let B := A.net.emit (.not (A.output 0))
    (⟨B.net, prefix_trans A.extension B.extension, B.output⟩, cost + A.net.rows.size + 8)
  | .and a b =>
    let (A, costA) := lower a N wire depth
    let (B, costB) := lower b A.net (fun v => A.keep (wire v)) (depth+1)
    let C := B.net.emit (.and (B.keep (A.output 0)) (B.output 0))
    (⟨C.net, prefix_trans (prefix_trans A.extension B.extension) C.extension, C.output⟩,
      costA + costB + B.net.rows.size + 8)
  | .or a b =>
    let (A, costA) := lower a N wire depth
    let (B, costB) := lower b A.net (fun v => A.keep (wire v)) (depth+1)
    let C := B.net.emit (.or (B.keep (A.output 0)) (B.output 0))
    (⟨C.net, prefix_trans (prefix_trans A.extension B.extension) C.extension, C.output⟩,
      costA + costB + B.net.rows.size + 8)

@[simp] theorem lower_erasure (e : Expr V) (N : Net m) (wire : V → Fin N.rows.size) (depth : Nat) :
    (lower e N wire depth).1 = single e N wire := by
  induction e generalizing N depth with
  | ref | const => rfl
  | not a ih =>
    let assemble (A : N.Block 1) : N.Block 1 :=
      let B := A.net.emit (.not (A.output 0))
      ⟨B.net, prefix_trans A.extension B.extension, B.output⟩
    exact congrArg assemble (ih N wire depth)
  | and a b ihA ihB =>
    let assemble (A : N.Block 1) (B : A.net.Block 1) : N.Block 1 :=
      let C := B.net.emit (.and (B.keep (A.output 0)) (B.output 0))
      ⟨C.net, prefix_trans (prefix_trans A.extension B.extension) C.extension, C.output⟩
    let A := (lower a N wire depth).1
    let move (P : N.Block 1) := fun v => P.keep (wire v)
    change assemble A (lower b A.net (move A) (depth+1)).1 = _
    calc
      _ = assemble A (single b A.net (move A)) :=
        congrArg (assemble A) (ihB A.net (move A) (depth+1))
      _ = _ := congrArg (fun P => assemble P (single b P.net (move P))) (ihA N wire depth)
  | or a b ihA ihB =>
    let assemble (A : N.Block 1) (B : A.net.Block 1) : N.Block 1 :=
      let C := B.net.emit (.or (B.keep (A.output 0)) (B.output 0))
      ⟨C.net, prefix_trans (prefix_trans A.extension B.extension) C.extension, C.output⟩
    let A := (lower a N wire depth).1
    let move (P : N.Block 1) := fun v => P.keep (wire v)
    change assemble A (lower b A.net (move A) (depth+1)).1 = _
    calc
      _ = assemble A (single b A.net (move A)) :=
        congrArg (assemble A) (ihB A.net (move A) (depth+1))
      _ = _ := congrArg (fun P => assemble P (single b P.net (move P))) (ihA N wire depth)

private def lowerMany (N : Net m) (wire : V → Fin N.rows.size) (depth : Nat) :
    (k : Nat) → (Fin k → Expr V) → N.Block k × Nat
  | 0, _ => (Block.empty N, 1)
  | k+1, expressions =>
    let (A, costA) := lower (expressions 0) N wire depth
    let (B, costB) := lowerMany A.net (fun v => A.keep (wire v)) (depth+1)
      k (expressions ∘ Fin.succ)
    (A.cons B, costA + costB + 4)

private theorem lowerMany_erasure (N : Net m) (wire : V → Fin N.rows.size) (depth k : Nat)
    (e : Fin k → Expr V) : (lowerMany N wire depth k e).1 = batchCore N wire k e := by
  induction k generalizing N depth with
  | zero => rfl
  | succ k ih =>
    let A := (lower (e 0) N wire depth).1
    let move (P : N.Block 1) := fun v => P.keep (wire v)
    change A.cons (lowerMany A.net (move A) (depth+1) k (e ∘ Fin.succ)).1 = _
    calc
      _ = A.cons (batchCore A.net (move A) k (e ∘ Fin.succ)) :=
        congrArg A.cons (ih A.net (move A) (depth+1) (e ∘ Fin.succ))
      _ = _ := congrArg (fun P => P.cons (batchCore P.net (move P) k (e ∘ Fin.succ)))
        (lower_erasure (e 0) N wire depth)


/-- The input wire resolver must cost at most one indexed query. Returned
block outputs are materialized again in an array rather than exposing the
batch's chain of predecessor lookups to later layers. -/
@[no_expose] def lowerBatch (N : Net m) (wire : V → Fin N.rows.size)
    (k : Nat) (e : Fin k → Expr V) : N.Block k × Nat :=
  let (B, charge) := lowerMany N wire 0 k e
  let outputs := Array.ofFn B.output
  (⟨B.net, B.extension, fun i => outputs[i.val]'(by simp [outputs])⟩,
    charge + (k + 1) * (k + 4))

theorem lowerBatch_erasure (N : Net m) (wire : V → Fin N.rows.size)
    (k : Nat) (e : Fin k → Expr V) : (lowerBatch N wire k e).1 = batch N wire k e := by
  exact congrArg (fun B : N.Block k =>
    let outputs := Array.ofFn B.output
    (⟨B.net, B.extension, fun i => outputs[i.val]'(by simp [outputs])⟩ : N.Block k))
    (lowerMany_erasure N wire 0 k e)

private theorem lower_size (e : Expr V) (N : Net m) (wire : V → Fin N.rows.size) (d : Nat) :
    (lower e N wire d).1.net.rows.size = N.rows.size + e.rows := by
  rw [lower_erasure, single_size]

theorem lower_bound (e : Expr V) (N : Net m) (wire : V → Fin N.rows.size) (d S D : Nat)
    (hs : N.rows.size + e.rows ≤ S) (hd : d + e.rows ≤ D) :
    (lower e N wire d).2 ≤ (2 * e.rows + 1) * (S + D + 8) := by
  let K := S + D + 8
  induction e generalizing N d with
  | ref v =>
    change d + 2 ≤ _
    simp only [Expr.rows] at hd ⊢
    omega
  | const b =>
    change N.rows.size + 8 ≤ _
    simp only [Expr.rows] at hs ⊢
    omega
  | not a ih =>
    simp only [Expr.rows] at hs hd ⊢
    let A := lower a N wire d
    have ha : A.2 ≤ (2 * a.rows + 1) * K := ih N wire d (by omega) (by omega)
    have hsize := lower_size a N wire d
    change A.1.net.rows.size = _ at hsize
    have happ : A.1.net.rows.size + 8 ≤ K := by dsimp [K]; omega
    change A.2 + A.1.net.rows.size + 8 ≤ (2 * (a.rows + 1) + 1) * K
    rw [Nat.add_assoc]
    exact (Nat.add_le_add ha happ).trans (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega))
  | and a b ihA ihB | or a b ihA ihB =>
    simp only [Expr.rows] at hs hd ⊢
    let A := lower a N wire d
    let B := lower b A.1.net (fun v => A.1.keep (wire v)) (d+1)
    have hA := lower_size a N wire d
    have hB := lower_size b A.1.net (fun v => A.1.keep (wire v)) (d+1)
    change A.1.net.rows.size = _ at hA
    change B.1.net.rows.size = _ at hB
    have ha : A.2 ≤ (2 * a.rows + 1) * K := ihA N wire d (by omega) (by omega)
    have hb : B.2 ≤ (2 * b.rows + 1) * K :=
      ihB A.1.net (fun v => A.1.keep (wire v)) (d+1) (by omega) (by omega)
    have happ : B.1.net.rows.size + 8 ≤ K := by dsimp [K]; omega
    change A.2 + B.2 + B.1.net.rows.size + 8 ≤ (2 * (a.rows + b.rows + 1) + 1) * K
    rw [Nat.add_assoc (A.2 + B.2)]
    exact (Nat.add_le_add (Nat.add_le_add ha hb) happ).trans (by
      rw [← Nat.add_mul, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega))

private theorem lowerMany_bound (N : Net m) (wire : V → Fin N.rows.size) (d k : Nat)
    (e : Fin k → Expr V) (g S D : Nat) (h : ∀ i, (e i).rows ≤ g)
    (hs : N.rows.size + k*g ≤ S) (hd : d+k+g ≤ D) :
    (lowerMany N wire d k e).2 ≤ 1 + k * ((2*g + 1)*(S+D+8) + 4) := by
  let K := ((2*g + 1)*(S+D+8) + 4)
  induction k generalizing N d with
  | zero => simp [lowerMany]
  | succ k ih =>
    let A := lower (e 0) N wire d
    let B := lowerMany A.1.net (fun v => A.1.keep (wire v)) (d+1) k (e ∘ Fin.succ)
    have hA := lower_size (e 0) N wire d
    change A.1.net.rows.size = _ at hA
    have h0 := h 0
    rw [Nat.succ_mul] at hs
    have ha : A.2 ≤ (2*g+1)*(S+D+8) :=
      (lower_bound (e 0) N wire d S D (by omega) (by omega)).trans
        (Nat.mul_le_mul_right _ (by omega))
    have hb : B.2 ≤ 1 + k*K :=
      ih A.1.net (fun v => A.1.keep (wire v)) (d+1) (e ∘ Fin.succ)
        (fun i => h i.succ) (by omega) (by omega)
    change A.2 + B.2 + 4 ≤ 1 + (k+1)*K
    rw [Nat.succ_mul]
    have hc := Nat.add_le_add_right (Nat.add_le_add ha hb) 4
    change A.2 + B.2 + 4 ≤ (2*g+1)*(S+D+8) + (1+k*K)+4 at hc
    unfold K at *
    omega

def lowerBatchBudget (start k g : Nat) :=
  1 + k * ((2*g+1)*(start+k*g+(k+g)+8)+4) + (k+1)*(k+4)

theorem lowerBatch_bound (N : Net m) (wire : V → Fin N.rows.size)
    (k : Nat) (e : Fin k → Expr V) (g : Nat) (h : ∀ i, (e i).rows ≤ g) :
    (lowerBatch N wire k e).2 ≤ lowerBatchBudget N.rows.size k g :=
  Nat.add_le_add_right
    (lowerMany_bound N wire 0 k e g (N.rows.size+k*g) (k+g) h le_rfl (by simp)) _

#print axioms lowerBatch
#print axioms lowerBatch_erasure
#print axioms lowerBatch_bound

end Net
end NativePost
