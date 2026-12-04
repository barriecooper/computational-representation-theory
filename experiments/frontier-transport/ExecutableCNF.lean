import FixedTableauCNF
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

namespace ExecutableCNF

open Incidence.BoundedTM0 Std.Sat
open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Tableau Cslib.BitString
open CircuitTransport TableauCNF FixedTableauCNF

/-- On explicit code, both validity checks and local clause construction can execute. -/
def fromCode (gs : List Gate) (out : Nat) (x : Fin n → Bool) :
    Option (CNF (Fin (n + gs.length))) :=
  if wf : Program.IsCodeFrom Cslib.Circuits.Boolean.signature n 0 gs then
    if hout : out < n + gs.length then
      some ((transport wf out hout).cnf ++ CNF.mk (inputUnits gs.length x).toArray)
    else none
  else none

theorem fromCode_valid (gs : List Gate) (out : Nat) (x : Fin n → Bool)
    (wf : Program.IsCodeFrom Cslib.Circuits.Boolean.signature n 0 gs)
    (hout : out < n + gs.length) :
    fromCode gs out x =
      some ((transport wf out hout).cnf ++ CNF.mk (inputUnits gs.length x).toArray) := by
  simp [fromCode, wf, hout]

theorem fromCode_rejects_iff (gs : List Gate) (out : Nat) (x : Fin n → Bool) :
    fromCode gs out x = none ↔
      ¬ (Program.IsCodeFrom Cslib.Circuits.Boolean.signature n 0 gs ∧ out < n + gs.length) := by
  by_cases wf : Program.IsCodeFrom Cslib.Circuits.Boolean.signature n 0 gs <;>
    by_cases hout : out < n + gs.length <;> simp [fromCode, wf, hout]

theorem fromCode_tableau (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    fromCode (gates (WritableTransport.machine m f) n (2 * n + f + 3))
        (outWire 1 (WritableTransport.Control q f) n (2 * n + f + 3)) x =
      some (fixedFormula m n f x) := by
  unfold fixedFormula formula machineCircuit
  exact fromCode_valid _ _ _ _ _

private def exampleCode : List Gate := [(.and, [0, 0]), (.not, [1]), (.const false, [])]

theorem code_controls :
    (fromCode exampleCode 2 (fun _ : Fin 1 => false)).isSome = true ∧
    (fromCode exampleCode 4 (fun _ : Fin 1 => false)).isNone = true ∧
    (fromCode [(.and, [0, 1])] 1 (fun _ : Fin 1 => false)).isNone = true ∧
    (fromCode [(.not, [])] 1 (fun _ : Fin 1 => false)).isNone = true := by decide

def indexWidth (v : Nat) : Nat := v.size

def writeLiteral (l : Literal (Fin v)) : List Bool :=
  l.2 :: binaryWord (indexWidth v) l.1.val

def readLiteral (v : Nat) : List Bool → Option (Literal (Fin v) × List Bool)
  | sign :: bits =>
    let word := bits.take (indexWidth v)
    let idx := binaryValue word
    if h : idx < v ∧ word.length = indexWidth v then
      some ((⟨idx, h.1⟩, sign), bits.drop (indexWidth v))
    else none
  | [] => none

@[simp] theorem writeLiteral_length (l : Literal (Fin v)) :
    (writeLiteral l).length = 1 + indexWidth v := by
  have h : l.1.val < 2 ^ indexWidth v := l.1.isLt.trans (Nat.lt_size_self v)
  rw [writeLiteral, List.length_cons, length_binaryWord h]
  omega

theorem readLiteral_write (l : Literal (Fin v)) (rest : List Bool) :
    readLiteral v (writeLiteral l ++ rest) = some (l, rest) := by
  obtain ⟨i, sign⟩ := l
  have h := i.isLt.trans (Nat.lt_size_self v)
  have hw : (binaryWord (indexWidth v) i.val).length = indexWidth v :=
    length_binaryWord h
  have ht := List.take_left' (l₂ := rest) hw
  have hd := List.drop_left' (l₂ := rest) hw
  simp [writeLiteral, readLiteral, ht, hd, hw, i.isLt]

def tag : Nat → List Bool
  | 1 => [false, true]
  | 2 => [true, false]
  | 3 => [true, true]
  | _ => [false, false]

def writePayload (clauses : List (CNF.Clause (Fin v))) : List Bool :=
  clauses.flatMap (fun c => tag c.size ++ c.literals.flatMap writeLiteral) ++ [false, false]

/-- The decoder exposes the ordered literal lists, with repetitions intact. -/
def readLiterals (v : Nat) : Nat → List Bool → Option (List (Literal (Fin v)) × List Bool)
  | 0, bits => some ([], bits)
  | k + 1, bits => do
    let (l, rest) ← readLiteral v bits
    let (ls, tail) ← readLiterals v k rest
    pure (l :: ls, tail)

theorem readLiterals_write (ls : List (Literal (Fin v))) (rest : List Bool) :
    readLiterals v ls.length (ls.flatMap writeLiteral ++ rest) = some (ls, rest) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp [readLiterals, List.append_assoc, readLiteral_write, ih]

/-- Fuel counts clause tags, including the terminator. Reject trailing data. -/
def readPayload (v : Nat) : Nat → List Bool → Option (List (List (Literal (Fin v))))
  | k + 1, a :: b :: bits =>
    let count := 2 * a.toNat + b.toNat
    if count = 0 then
      if bits.isEmpty then some [] else none
    else do
      let (ls, rest) ← readLiterals v count bits
      let clauses ← readPayload v k rest
      pure (ls :: clauses)
  | _, _ => none

theorem readPayload_write (clauses : List (CNF.Clause (Fin v)))
    (h : ∀ c ∈ clauses, 1 ≤ c.size ∧ c.size ≤ 3) (fuel : Nat)
    (hf : clauses.length < fuel) :
    readPayload v fuel (writePayload clauses) = some (clauses.map CNF.Clause.literals) := by
  induction clauses generalizing fuel with
  | nil =>
    cases fuel with
    | zero => simp at hf
    | succ fuel => rfl
  | cons c cs ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hsize := h c (by simp)
      have htail := ih (fun d hd => h d (List.mem_cons_of_mem c hd)) fuel (by simpa using hf)
      have hl := readLiterals_write c.literals (writePayload cs)
      rw [CNF.Clause.length_literals] at hl
      have hs : c.size = 1 ∨ c.size = 2 ∨ c.size = 3 := by omega
      have hw : writePayload (c :: cs) =
          tag c.size ++ (c.literals.flatMap writeLiteral ++ writePayload cs) := by
        simp [writePayload, List.append_assoc]
      rw [hw]
      rcases hs with hs | hs | hs <;>
        rw [hs] at hl <;>
        simp [hs, tag, readPayload, hl, htail]

def gammaHeader (v : Nat) : List Bool :=
  List.replicate ((v + 1).size - 1) false ++ binaryWord (v + 1).size (v + 1)

def writeBits (f : CNF (Fin v)) : List Bool :=
  gammaHeader v ++ writePayload f.clauses.toList

theorem gammaHeader_length (v : Nat) :
    (gammaHeader v).length = 2 * (v + 1).log2 + 1 := by
  have he : (v + 1).size = (v + 1).log2 + 1 := by
    have hlog := (Nat.log2_eq_iff (n := v + 1) (k := (v + 1).log2) (by omega)).mp rfl
    exact le_antisymm (Nat.size_le.mpr hlog.2) (Nat.lt_size.mpr hlog.1)
  rw [gammaHeader, List.length_append, List.length_replicate,
    length_binaryWord (Nat.lt_size_self (v + 1)), he]
  omega

private theorem literal_bits_length (ls : List (Literal (Fin v))) :
    (ls.flatMap writeLiteral).length = ls.length * (1 + indexWidth v) := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.flatMap_cons, List.length_append, writeLiteral_length, ih, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem clause_bits_length (clauses : List (CNF.Clause (Fin v))) :
    (clauses.flatMap (fun c => tag c.size ++ c.literals.flatMap writeLiteral)).length =
      2 * clauses.length + (clauses.map CNF.Clause.size).sum * (1 + indexWidth v) := by
  have tagLength (n : Nat) : (tag n).length = 2 := by
    unfold tag
    split <;> rfl
  induction clauses with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append, tagLength, literal_bits_length,
      CNF.Clause.length_literals, ih, List.length_cons, List.map_cons, List.sum_cons,
      Nat.mul_add, Nat.add_mul]
    omega

theorem writeBits_length (f : CNF (Fin v)) :
    (writeBits f).length = 2 * (v + 1).log2 + 1 +
      2 * (f.clauses.size + 1) +
      (f.clauses.toList.map CNF.Clause.size).sum * (1 + indexWidth v) := by
  simp only [writeBits, writePayload, List.length_append, gammaHeader_length, clause_bits_length,
    Array.length_toList, List.length_cons, List.length_nil]
  omega

/-- Validate the header against the declared type and decode the complete payload. -/
def readBits (v fuel : Nat) (bits : List Bool) : Option (List (List (Literal (Fin v)))) :=
  if bits.take (gammaHeader v).length = gammaHeader v then
    readPayload v fuel (bits.drop (gammaHeader v).length)
  else none

theorem readBits_write (f : CNF (Fin v))
    (h : ∀ c ∈ f.clauses.toList, 1 ≤ c.size ∧ c.size ≤ 3) (fuel : Nat)
    (hf : f.clauses.size < fuel) :
    readBits v fuel (writeBits f) = some (f.clauses.toList.map CNF.Clause.literals) := by
  simp only [readBits, writeBits, List.take_left, List.drop_left]
  exact readPayload_write _ h _ (by simpa using hf)

open Incidence.BooleanCircuit

private theorem rowWidths (C : Circuit n v) (i : Fin v) (c : CNF.Clause (Fin v))
    (h : c ∈ C.rowClauses i) : 1 ≤ c.size ∧ c.size ≤ 3 := by
  cases hr : C.row i with
  | input j =>
    cases hp : C.inputRep j <;> simp [Circuit.rowClauses, hr, hp] at h
    rcases h with rfl | rfl <;> simp [unitClause]
  | constant b =>
    simp [Circuit.rowClauses, hr, Node.clauses] at h
    subst c
    simp [unitClause]
  | and a b | or a b =>
    simp [Circuit.rowClauses, hr, Node.clauses] at h
    rcases h with rfl | rfl | rfl <;> simp [unitClause]
  | not a =>
    simp [Circuit.rowClauses, hr, Node.clauses] at h
    rcases h with rfl | rfl <;> simp [unitClause]

theorem circuit_input_widths (C : Circuit n (n + extra)) (x : Fin n → Bool)
    (c : CNF.Clause (Fin (n + extra)))
    (h : c ∈ (C.cnf ++ CNF.mk (inputUnits extra x).toArray).clauses.toList) :
    1 ≤ c.size ∧ c.size ≤ 3 := by
  change c ∈ (C.emitted.toArray ++ (inputUnits _ x).toArray).toList at h
  rw [Array.toList_append] at h
  change c ∈ (C.emitted ++ inputUnits _ x) at h
  rcases List.mem_append.mp h with h | h
  · rw [Circuit.emitted, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨i, _, hi⟩
    · simp [unitClause]
    · exact rowWidths _ i c hi
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    simp [unitClause]

theorem fixedWidths (m : Table q 2) (n f : Nat) (x : Fin n → Bool)
    (c : CNF.Clause (Fin (wireCount m n f))) (h : c ∈ (fixedFormula m n f x).clauses.toList) :
    1 ≤ c.size ∧ c.size ≤ 3 :=
  circuit_input_widths (machineCircuit m n f) x c h

def bitsFromCode (gs : List CircuitTransport.Gate) (out : Nat) (x : Fin n → Bool) :
    Option (List Bool) :=
  (fromCode gs out x).map writeBits

theorem bitsFromCode_tableau (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    bitsFromCode (gates (WritableTransport.machine m f) n (2 * n + f + 3))
        (outWire 1 (WritableTransport.Control q f) n (2 * n + f + 3)) x =
      some (writeBits (fixedFormula m n f x)) :=
  congrArg (Option.map writeBits) (fromCode_tableau m n f x)

theorem readFixed_write (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    let cnf := fixedFormula m n f x
    readBits (wireCount m n f) (cnf.clauses.size + 1) (writeBits cnf) =
      some (cnf.clauses.toList.map CNF.Clause.literals) :=
  readBits_write _ (fixedWidths m n f x) _ (by omega)

/-- The width is the least width with room for the specified wire range plus one. -/
theorem least_indexWidth (v k : Nat) : indexWidth v ≤ k ↔ v + 1 ≤ 2 ^ k := by
  unfold indexWidth
  rw [Nat.size_le]
  omega

/-- At the encoded length as parser fuel, the decoded clauses have the original SAT semantics. -/
def EncodedSat (v : Nat) (bits : List Bool) : Prop :=
  ∃ (clauses : List (List (Literal (Fin v)))) (s : Fin v → Bool), readBits v bits.length bits = some clauses ∧
    clauses.all (fun ls => ls.any fun (i, b) => s i == b) = true

theorem encodedSat_write (f : CNF (Fin v))
    (h : ∀ c ∈ f.clauses.toList, 1 ≤ c.size ∧ c.size ≤ 3) :
    EncodedSat v (writeBits f) ↔ ∃ s, f.Sat s := by
  have hf : f.clauses.size < (writeBits f).length := by
    rw [writeBits_length]
    omega
  have he : readBits v (writeBits f).length (writeBits f) =
      some (f.clauses.toList.map CNF.Clause.literals) := readBits_write f h _ hf
  have hs (s : Fin v → Bool) :
      (f.clauses.toList.map CNF.Clause.literals).all
        (fun ls => ls.any fun (i, b) => s i == b) = true ↔ f.Sat s := by
    simp [CNF.Sat, CNF.eval, CNF.Clause.eval, List.all_map, Function.comp_def]
  constructor
  · rintro ⟨clauses, s, hread, heval⟩
    rw [he, Option.some.injEq] at hread
    subst clauses
    exact ⟨s, (hs s).mp heval⟩
  · rintro ⟨s, hsat⟩
    exact ⟨_, s, he, (hs s).mpr hsat⟩

theorem fixedBits_accepts (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    EncodedSat (wireCount m n f) (writeBits (fixedFormula m n f x)) ↔ Accepts m n f x :=
  (encodedSat_write _ (fixedWidths m n f x)).trans (fixedFormula_accepts m n f x)

theorem fixedBits_polynomial (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    let P := wirePolynomial q n f
    (writeBits (fixedFormula m n f x)).length ≤
      2 * (P + 1) + 1 + 2 * (3 * P + 2 + n) + (7 * P + 1 + n) * (1 + P) := by
  dsimp only
  rw [writeBits_length]
  obtain ⟨hc, hl⟩ := fixedFormula_bounds m n f x
  have hv := wireCount_eq m n f
  have hw : indexWidth (wireCount m n f) ≤ wirePolynomial q n f := by
    rw [hv]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hh : (wireCount m n f + 1).log2 ≤ wirePolynomial q n f + 1 :=
    (Nat.log2_le_self _).trans (Nat.le_of_eq (congrArg (· + 1) hv))
  have hp := Nat.mul_le_mul hl (Nat.add_le_add_left hw 1)
  omega

/-- Per-length size evidence for any polynomially bounded numeric fuel schedule. -/
theorem fixedBits_size_family (m : Table q 2) (fuel : Nat → Nat)
    (hf : Cslib.PolynomiallyBounded fuel) (input : (n : Nat) → Fin n → Bool) :
    Cslib.PolynomiallyBounded fun n =>
      (writeBits (fixedFormula m n (fuel n) (input n))).length := by
  apply Cslib.PolynomiallyBounded.mono_of_le
    (g := fun n =>
      let P := wirePolynomial q n (fuel n)
      2 * (P + 1) + 1 + 2 * (3 * P + 2 + n) + (7 * P + 1 + n) * (1 + P))
  · dsimp [wirePolynomial]
    fun_prop
  · exact fun n => fixedBits_polynomial m n (fuel n) (input n)

theorem bit_controls :
    readPayload 2 2 [false, true, true, true, false, false, false] = none ∧
    readPayload 2 2 [false, true, true, false] = none ∧
    readPayload 2 1 [false, false, true] = none ∧
    readBits 1 1 [] = none ∧
    readPayload 2 2 [false, true, true, false, true, false, false] =
      some [[(⟨1, by decide⟩, true)]] := by decide

#print axioms Program.instDecidableIsCodeFrom
#print axioms binaryWord
#print axioms binaryValue
#print axioms length_binaryWord
#print axioms binaryValue_binaryWord
#print axioms fromCode
#print axioms fromCode_valid
#print axioms fromCode_rejects_iff
#print axioms fromCode_tableau
#print axioms code_controls
#print axioms readLiteral_write
#print axioms readPayload_write
#print axioms writeBits
#print axioms writeBits_length
#print axioms readBits_write
#print axioms circuit_input_widths
#print axioms fixedWidths
#print axioms bitsFromCode
#print axioms bitsFromCode_tableau
#print axioms readFixed_write
#print axioms least_indexWidth
#print axioms encodedSat_write
#print axioms fixedBits_accepts
#print axioms fixedBits_polynomial
#print axioms fixedBits_size_family
#print axioms bit_controls

end ExecutableCNF
