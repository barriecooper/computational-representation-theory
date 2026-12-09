module

public import Std.Sat.CNF.Sat
import Mathlib.Algebra.Order.Ring.Nat
public import Init.Data.BitVec.Lemmas
import all Std.Sat.CNF.Sat

@[expose] public section

namespace NativePost.Bits

open Std.Sat

/-- Big-endian fixed-width bits. BitVec supplies both arithmetic directions. -/
def binary (w a : Nat) : List Bool :=
  List.ofFn fun i : Fin w => (BitVec.ofNat w a).getMsbD i.val

def value (bs : List Bool) : Nat := (BitVec.ofBoolListBE bs).toNat

@[simp] theorem binary_length (w a : Nat) : (binary w a).length = w := by simp [binary]

theorem value_binary (w a : Nat) : value (binary w a) = a % 2^w := by
  have he : (BitVec.ofBoolListBE (binary w a)).cast (binary_length w a) = BitVec.ofNat w a := by
    apply BitVec.eq_of_getMsbD_eq
    intro i hi
    rw [BitVec.getMsbD_cast, BitVec.getMsbD_ofBoolListBE, List.getD_eq_getElem?_getD]
    have hb : i < (binary w a).length := by simpa using hi
    rw [List.getElem?_eq_getElem hb]
    simp [binary]
  simpa [value] using congrArg BitVec.toNat he

/-- Gamma code of the positive integer one greater than the variable count. -/
def header (v : Nat) : List Bool :=
  let k := (v + 1).log2
  List.replicate k false ++ true :: binary k (v + 1)

def readHeader : List Bool → Nat → Option (Nat × List Bool)
  | [], _ => none
  | false :: rest, k => readHeader rest (k + 1)
  | true :: rest, k =>
    if k ≤ rest.length then some (2^k + value (rest.take k) - 1, rest.drop k) else none

theorem read_header (v : Nat) (rest : List Bool) :
    readHeader (header v ++ rest) 0 = some (v, rest) := by
  let k := (v + 1).log2
  have scan (j acc : Nat) (bs : List Bool) : readHeader (List.replicate j false ++ bs) acc =
      readHeader bs (acc + j) := by
    induction j generalizing acc with
    | zero => simp
    | succ j ih => simp [List.replicate_succ, readHeader, ih, Nat.add_right_comm, Nat.add_assoc]
  have hlo : 2^k ≤ v + 1 := Nat.log2_self_le (by omega)
  have hhi : v + 1 < 2^(k+1) := Nat.lt_log2_self
  have hp : v + 1 < 2^k + 2^k := by simpa [Nat.pow_succ, Nat.mul_two] using hhi
  have hm : (v + 1) % 2^k = (v + 1) - 2^k := by
    rw [Nat.mod_eq_sub_mod hlo, Nat.mod_eq_of_lt (by omega)]
  change readHeader ((List.replicate k false ++ true :: binary k (v+1)) ++ rest) 0 = _
  rw [List.append_assoc, scan]
  simp only [Nat.zero_add, List.cons_append, readHeader, List.length_append, binary_length,
    Nat.le_add_right, ite_true]
  rw [List.take_left' (l₂ := rest) (binary_length k (v + 1)),
    List.drop_left' (l₂ := rest) (binary_length k (v + 1)), value_binary, hm]
  congr 2
  omega

def indexWidth (v : Nat) : Nat := if v = 0 then 0 else v.log2 + 1

def literal (l : Literal (Fin v)) : List Bool :=
  l.2 :: binary (indexWidth v) l.1.val

def readLiteral (v : Nat) : List Bool → Option (Literal (Fin v) × List Bool)
  | [] => none
  | sign :: rest =>
    let i := value (rest.take (indexWidth v))
    if h : i < v ∧ (indexWidth v) ≤ rest.length then some ((⟨i, h.1⟩, sign), rest.drop (indexWidth v))
    else none

theorem read_literal (l : Literal (Fin v)) (rest : List Bool) :
    readLiteral v (literal l ++ rest) = some (l, rest) := by
  rcases l with ⟨i, b⟩
  have hi : i.val < 2 ^ (indexWidth v) := by
    have hv : v ≠ 0 := by have := i.isLt; omega
    exact i.isLt.trans (by simpa [indexWidth, hv] using (Nat.lt_log2_self (n := v)))
  simp only [literal, List.cons_append, readLiteral]
  have take := List.take_left' (l₂ := rest) (binary_length (indexWidth v) i.val)
  have drop := List.drop_left' (l₂ := rest) (binary_length (indexWidth v) i.val)
  simp [take, drop, value_binary, Nat.mod_eq_of_lt hi, i.isLt]

def readLiterals (v : Nat) : Nat → List Bool → Option (List (Literal (Fin v)) × List Bool)
  | 0, bs => some ([], bs)
  | k + 1, bs => do
    let (l, bs) ← readLiteral v bs
    let (ls, bs) ← readLiterals v k bs
    pure (l :: ls, bs)

theorem read_literals (ls : List (Literal (Fin v))) (rest : List Bool) :
    readLiterals v ls.length (ls.flatMap literal ++ rest) = some (ls, rest) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp [readLiterals, List.append_assoc, read_literal, ih]

def tag (width : Nat) : List Bool :=
  [decide (2 ≤ width), decide (width % 2 = 1)]

def clause (c : CNF.Clause (Fin v)) : List Bool :=
  tag c.size ++ c.literals.flatMap literal

def payload (cs : List (CNF.Clause (Fin v))) : List Bool :=
  cs.flatMap clause ++ [false, false]

def readPayload (v : Nat) : Nat → List Bool → Option (List (List (Literal (Fin v))))
  | r + 1, a :: b :: bs =>
    let k := 2 * a.toNat + b.toNat
    if k = 0 then
      if bs.isEmpty then some [] else none
    else do
      let (ls, rest) ← readLiterals v k bs
      let cs ← readPayload v r rest
      pure (ls :: cs)
  | _, _ => none

theorem read_payload (cs : List (CNF.Clause (Fin v))) (r : Nat)
    (widths : ∀ c ∈ cs, 1 ≤ c.size ∧ c.size ≤ 3) (fuel : cs.length < r) :
    readPayload v r (payload cs) = some (cs.map CNF.Clause.literals) := by
  induction cs generalizing r with
  | nil =>
    cases r with
    | zero => simp at fuel
    | succ r => rfl
  | cons c cs ih =>
    cases r with
    | zero => simp at fuel
    | succ r =>
      have hw := widths c (by simp)
      have ht := ih r (fun d hd => widths d (by simp [hd])) (by simpa using fuel)
      have hr := read_literals c.literals (payload cs)
      rw [CNF.Clause.length_literals] at hr
      have hc : c.size = 1 ∨ c.size = 2 ∨ c.size = 3 := by omega
      have he : payload (c :: cs) = tag c.size ++ (c.literals.flatMap literal ++ payload cs) := by
        simp [payload, clause, List.append_assoc]
      rw [he]
      rcases hc with h | h | h <;>
        simp [h, tag, readPayload, h ▸ hr, ht]

def write (f : CNF (Fin v)) : List Bool := header v ++ payload f.clauses.toList

theorem clause_length (c : CNF.Clause (Fin v)) :
    (clause c).length = 2 + c.size * (1 + indexWidth v) := by
  have h (ls : List (Literal (Fin v))) :
      (ls.flatMap literal).length = ls.length * (1 + indexWidth v) := by
    induction ls with
    | nil => simp
    | cons l ls ih =>
      simp [literal, ih, Nat.succ_mul, Nat.add_assoc, Nat.add_comm]
  simp [clause, tag, h, CNF.Clause.length_literals]; omega

theorem write_length (f : CNF (Fin v)) :
    (write f).length = (2 * (v + 1).log2 + 1) + 2 * (f.clauses.size + 1) +
      (f.clauses.toList.map CNF.Clause.size).sum * (1 + indexWidth v) := by
  have h (cs : List (CNF.Clause (Fin v))) :
      (cs.flatMap clause).length = 2 * cs.length +
        (cs.map CNF.Clause.size).sum * (1 + indexWidth v) := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.flatMap_cons, List.length_append, clause_length, ih,
        List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ, Nat.add_mul]
      omega
  simp only [write, header, payload, List.length_append, List.length_replicate,
    List.length_cons, binary_length, h, Array.length_toList, List.length_nil]
  omega

def decode (bs : List Bool) : Option (Σ v, List (List (Literal (Fin v)))) := do
  let (v, rest) ← readHeader bs 0
  let cs ← readPayload v rest.length rest
  pure ⟨v, cs⟩

def Satisfiable (bs : List Bool) : Prop :=
  ∃ v cs, decode bs = some ⟨v, cs⟩ ∧
    ∃ a : Fin v → Bool, cs.all (fun c => c.any fun (i, b) => a i == b) = true

theorem payload_has_fuel (cs : List (CNF.Clause (Fin v))) : cs.length < (payload cs).length := by
  induction cs with
  | nil => simp [payload]
  | cons c cs ih =>
    simp only [payload, List.flatMap_cons, List.append_assoc, List.length_append,
      List.length_cons, List.length_nil, clause, tag] at ih ⊢
    omega

theorem decode_write (f : CNF (Fin v))
    (h : ∀ c ∈ f.clauses.toList, 1 ≤ c.size ∧ c.size ≤ 3) :
    decode (write f) = some ⟨v, f.clauses.toList.map CNF.Clause.literals⟩ := by
  simp [decode, write, read_header, read_payload _ _ h (payload_has_fuel _)]

theorem satisfiable_write (f : CNF (Fin v))
    (h : ∀ c ∈ f.clauses.toList, 1 ≤ c.size ∧ c.size ≤ 3) :
    Satisfiable (write f) ↔ ∃ a, f.Sat a := by
  rw [Satisfiable, decode_write f h]
  constructor
  · rintro ⟨w, cs, equality, a, ha⟩
    cases Option.some.inj equality
    exact ⟨a, by simpa [CNF.Sat, CNF.eval, CNF.Clause.eval] using ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨v, _, rfl, a, by simpa [CNF.Sat, CNF.eval, CNF.Clause.eval] using ha⟩

def checkedWrite (f : CNF (Fin v)) : Option (List Bool) :=
  if f.clauses.all (fun c => 1 ≤ c.size && c.size ≤ 3) then some (write f) else none

#print axioms write
#print axioms write_length
#print axioms decode_write
#print axioms satisfiable_write

end NativePost.Bits
