module

public import CRT.Foundations.DAG.Syntax
public import CRT.Transformations.PresentationContraction

@[expose] public section

namespace Incidence.ReciprocalSchedule

open PresentationContraction (ChargedOperation)
open scoped BigOperators

variable {V R : Type*} [DecidableEq V] [CommRing R]

/-- Ordered references to registers or explicitly supplied constants. -/
inductive Operand (V R : Type*)
  | register (key : V)
  | constant (value : R)

def Operand.read (state : V → R) : Operand V R → R
  | .register key => state key
  | .constant value => value

/-- Inputs are the initial register state. A write reads the previous state.
The caller supplies a partial inverse oracle and its correctness contract. -/
inductive Instruction (V R : Type*)
  | add (dst : V) (left right : Operand V R)
  | sub (dst : V) (left right : Operand V R)
  | mul (dst : V) (left right : Operand V R)
  | inv (dst : V) (operand : Operand V R)

def Instruction.charge : Instruction V R → ChargedOperation
  | .add .. | .sub .. => .add
  | .mul .. => .mul
  | .inv .. => .div

def Instruction.run (inverse : R → Option R) (state : V → R) :
    Instruction V R → Option (V → R)
  | .add dst l r => some (Function.update state dst (l.read state + r.read state))
  | .sub dst l r => some (Function.update state dst (l.read state - r.read state))
  | .mul dst l r => some (Function.update state dst (l.read state * r.read state))
  | .inv dst a => (inverse (a.read state)).map (Function.update state dst)

def run (inverse : R → Option R) (state : V → R) :
    List (Instruction V R) → Option (V → R)
  | [] => some state
  | op :: rest => (op.run inverse state).bind fun next => run inverse next rest

def cost (ops : List (Instruction V R)) : ℕ × ℕ × ℕ :=
  ChargedOperation.counts (ops.map Instruction.charge)

theorem run_append (inverse : R → Option R) (state : V → R) (a b : List (Instruction V R)) :
    run inverse state (a ++ b) = (run inverse state a).bind fun next => run inverse next b := by
  induction a generalizing state with
  | nil => rfl
  | cons op rest ih => simp [run, ih, Option.bind_assoc]

omit [DecidableEq V] [CommRing R] in
theorem cost_append (a b : List (Instruction V R)) :
    cost (a ++ b) = ((cost a).1 + (cost b).1,
      (cost a).2.1 + (cost b).2.1, (cost a).2.2 + (cost b).2.2) := by
  simp only [cost, List.map_append, ChargedOperation.counts_append]

/-- Multiply supplied inputs into a separate accumulator. The accumulator is
initialised by the caller, and the operand list determines order and multiplicity. -/
def accumulate (keys : List V) : List (Instruction (Option V) R) :=
  keys.map fun key => .mul none (.register none) (.register (some key))

theorem run_accumulate (inverse : R → Option R) (state : Option V → R) (keys : List V) :
    run inverse state (accumulate keys) =
      some (Function.update state none (state none * (keys.map fun k => state (some k)).prod)) := by
  induction keys generalizing state with
  | nil => simp [accumulate, run]
  | cons k keys ih =>
    change run inverse (Function.update state none (state none * state (some k)))
      (accumulate keys) = _
    rw [ih]
    simp [List.prod_cons, mul_assoc, Function.update_idem]

omit [DecidableEq V] [CommRing R] in
theorem cost_accumulate (keys : List V) : cost (accumulate (R := R) keys) = (0, keys.length, 0) := by
  induction keys with
  | nil => simp [accumulate, cost, ChargedOperation.counts_nil]
  | cons k keys ih =>
    change cost ([Instruction.mul none (.register none) (.register (some k))] ++
      accumulate (R := R) keys) = _
    rw [cost_append, ih]
    simp [cost, Instruction.charge, ChargedOperation.counts_single_mul, Nat.add_comm]

/-- Group product followed by a single admissible inverse of that product.
The product may be assembled once and its register reused by later instructions. -/
def invertProduct (keys : List V) : List (Instruction (Option V) R) :=
  accumulate keys ++ [.inv none (.register none)]

theorem run_invertProduct (inverse : R → Option R) (state : Option V → R) (keys : List V) :
    run inverse state (invertProduct keys) =
      (inverse (state none * (keys.map fun k => state (some k)).prod)).map
        (Function.update state none) := by
  rw [invertProduct, run_append, run_accumulate]
  simp only [run, Option.bind, Instruction.run, Operand.read, Function.update_self]
  cases inverse (state none * (keys.map fun k => state (some k)).prod) <;>
    simp [Function.update_idem]

omit [DecidableEq V] [CommRing R] in
theorem cost_invertProduct (keys : List V) :
    cost (invertProduct (R := R) keys) = (0, keys.length, 1) := by
  rw [invertProduct, cost_append, cost_accumulate]
  simp [cost, Instruction.charge, ChargedOperation.counts_single_div]

/-- A successful batch run returns the reciprocal of its incoming prefix,
each input reciprocal in input order, and the multiplication count.
The recursion saves the prefix before extending it. On return it uses the
same extended-prefix inverse for the output and the reverse update. -/
def batchAux (inverse : R → Option R) (acc : R) :
    List R → Option (R × List R × ℕ)
  | [] => (inverse acc).map fun q => (q, [], 0)
  | x :: xs =>
    (batchAux inverse (acc * x) xs).map fun (q, out, muls) =>
      (x * q, (acc * q) :: out, muls + 3)

def batch (inverse : R → Option R) : List R → Option (List R × (ℕ × ℕ × ℕ))
  | [] => some ([], (0, 0, 0))
  | x :: xs =>
    (batchAux inverse 1 (x :: xs)).map fun (_, out, muls) => (out, (0, muls, 1))

theorem batchAux_none_iff (inverse : R → Option R) (acc : R) (xs : List R) :
    batchAux inverse acc xs = none ↔ inverse (acc * xs.prod) = none := by
  induction xs generalizing acc with
  | nil => simp [batchAux]
  | cons x xs ih => simp [batchAux, ih, List.prod_cons, mul_assoc]

theorem batchAux_spec (inverse : R → Option R)
    (sound : ∀ x q, inverse x = some q → x * q = 1)
    (acc : R) (xs : List R) (q : R) (out : List R) (muls : ℕ)
    (h : batchAux inverse acc xs = some (q, out, muls)) :
    acc * q = 1 ∧ List.Forall₂ (fun x y => x * y = 1) xs out ∧
      muls = 3 * xs.length := by
  induction xs generalizing acc q out muls with
  | nil =>
    cases he : inverse acc with
    | none => simp [batchAux, he] at h
    | some inv =>
      simp [batchAux, he] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨sound _ _ he, .nil, by simp⟩
  | cons x xs ih =>
    cases he : batchAux inverse (acc * x) xs with
    | none => simp [batchAux, he] at h
    | some result =>
      obtain ⟨inv, tail, m⟩ := result
      simp [batchAux, he] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨hs, ht, hm⟩ := ih _ _ _ _ he
      refine ⟨by rwa [← mul_assoc], .cons ?_ ht, ?_⟩
      · rwa [← mul_assoc, mul_comm x acc]
      · simp [hm, Nat.mul_succ]

theorem batch_spec (inverse : R → Option R)
    (sound : ∀ x q, inverse x = some q → x * q = 1)
    (xs out : List R) (b : ℕ × ℕ × ℕ) (h : batch inverse xs = some (out, b)) :
    List.Forall₂ (fun x y => x * y = 1) xs out ∧
      b = (0, 3 * xs.length, if xs.isEmpty then 0 else 1) := by
  cases xs with
  | nil =>
    simp [batch] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.nil, rfl⟩
  | cons x xs =>
    cases he : batchAux inverse 1 (x :: xs) with
    | none => simp [batch, he] at h
    | some result =>
      obtain ⟨q, outputs, muls⟩ := result
      simp [batch, he] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨_, hrec, hcost⟩ := batchAux_spec inverse sound _ _ _ _ _ he
      exact ⟨hrec, by simp [hcost]⟩

/-- Share the partial products of an ordered group. The first component is
the suffix product of the remaining input. The outputs are complementary
products including the supplied incoming prefix. -/
def complements (acc : R) : List R → R × List R × ℕ
  | [] => (1, [], 0)
  | x :: xs =>
    let (suffix, values, muls) := complements (acc * x) xs
    (x * suffix, (acc * suffix) :: values, muls + 3)

theorem complements_product_cost (acc : R) (xs : List R) :
    (complements acc xs).1 = xs.prod ∧
      (complements acc xs).2.2 = 3 * xs.length := by
  induction xs generalizing acc with
  | nil => simp [complements]
  | cons x xs ih =>
    obtain ⟨hp, hc⟩ := ih (acc * x)
    simp [complements, List.prod_cons, hp, hc, Nat.mul_succ]

theorem complements_at_split (acc : R) (before after : List R) (x : R) :
    ((complements acc (before ++ x :: after)).2.1)[before.length]? =
      some (acc * before.prod * after.prod) := by
  induction before generalizing acc with
  | nil => simp [complements, (complements_product_cost (acc * x) after).1]
  | cons y before ih => simp [complements, ih, List.prod_cons, mul_assoc]

/-- Reconstruct all singleton reciprocals from a supplied group reciprocal. -/
def reconstruct (groupInverse : R) (xs : List R) : List R × ℕ :=
  let (_, values, muls) := complements groupInverse xs
  (values, muls)

theorem reconstruct_at_split (s : R) (before after : List R) (x : R) :
    (reconstruct s (before ++ x :: after)).1[before.length]? =
      some (s * before.prod * after.prod) :=
  complements_at_split s before after x

theorem reconstruct_cost (s : R) (xs : List R) :
    (reconstruct s xs).2 = 3 * xs.length :=
  (complements_product_cost s xs).2

theorem batch_nonempty_none_iff (inverse : R → Option R) (x : R) (xs : List R) :
    batch inverse (x :: xs) = none ↔ inverse ((x :: xs).prod) = none := by
  simpa [batch] using batchAux_none_iff inverse (1 : R) (x :: xs)

end Incidence.ReciprocalSchedule
