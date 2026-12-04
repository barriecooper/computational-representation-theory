module

public import Incidence.NativePost.PostEncoding
import Mathlib.Tactic.FinCases

@[expose] public section

namespace NativePost.Request

open Incidence.BoundedTM0 Turing

/-- A fixed-word request. The table, length and fuel also determine the
symbolic graph, independently of the value of `word`. -/
structure Input where
  q : Nat
  table : Table q 2
  n : Nat
  fuel : Nat
  word : Fin n → Bool

def unary (n : Nat) : List Bool := List.replicate n true ++ [false]

def readUnary : List Bool → Option (Nat × List Bool)
  | false :: rest => some (0, rest)
  | true :: rest => (readUnary rest).map fun (n, tail) => (n + 1, tail)
  | [] => none

@[simp] theorem read_unary (n : Nat) (tail : List Bool) :
    readUnary (unary n ++ tail) = some (n, tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (readUnary (unary n ++ tail)).map _ = _
    rw [ih]
    rfl

def encodeStmt : TM0.Stmt Symbol → List Bool
  | .move .left => [false, false]
  | .move .right => [false, true]
  | .write a => [true, false] ++ Bits.binary 2 a.val

def readStmt : List Bool → Option (TM0.Stmt Symbol × List Bool)
  | false :: false :: rest => some (.move .left, rest)
  | false :: true :: rest => some (.move .right, rest)
  | true :: false :: a :: b :: rest =>
    let i := Bits.value [a, b]
    if h : i < 3 then some (.write ⟨i, h⟩, rest) else none
  | _ => none

@[simp] theorem read_stmt (s : TM0.Stmt Symbol) (tail : List Bool) :
    readStmt (encodeStmt s ++ tail) = some (s, tail) := by
  cases s with
  | move d => cases d <;> rfl
  | write a => fin_cases a <;> rfl

/-- The least width for a state index below `q+1`. A one-state table
needs no destination bits. -/
def destWidth (q : Nat) : Nat := Bits.indexWidth q

def encodeEntry : Option (Action q 2) → List Bool
  | none => [false]
  | some (dest, stmt) => true :: (Bits.binary (destWidth q) dest.val ++ encodeStmt stmt)

def readEntry (q : Nat) : List Bool → Option (Option (Action q 2) × List Bool)
  | [] => none
  | false :: rest => some (none, rest)
  | true :: rest => do
    let k := destWidth q
    let index := Bits.value (rest.take k)
    if h : index < q + 1 ∧ k ≤ rest.length then
      let (stmt, tail) ← readStmt (rest.drop k)
      some (some (⟨index, h.1⟩, stmt), tail)
    else none

@[simp] theorem read_entry (a : Option (Action q 2)) (tail : List Bool) :
    readEntry q (encodeEntry a ++ tail) = some (a, tail) := by
  rcases a with _ | ⟨i, stmt⟩
  · rfl
  · have hi : i.val < 2 ^ destWidth q := by
      unfold destWidth Bits.indexWidth
      split
      · have h := i.isLt
        simp_all
      · exact (Nat.lt_succ_iff.mp i.isLt).trans_lt Nat.lt_log2_self
    let k := destWidth q
    let front := Bits.binary k i.val
    let rest := encodeStmt stmt ++ tail
    have ht : (front ++ rest).take k = front := List.take_left' (Bits.binary_length _ _)
    have hd : (front ++ rest).drop k = rest := List.drop_left' (Bits.binary_length _ _)
    have hl : k ≤ (front ++ rest).length := by simp [front]
    have hv : Bits.value front = i.val := by
      rw [show front = Bits.binary (destWidth q) i.val from rfl, Bits.value_binary,
        Nat.mod_eq_of_lt hi]
    have he : (encodeEntry (some (i, stmt)) ++ tail) = true :: (front ++ rest) := by
      simp [encodeEntry, front, rest, k]
    rw [he]
    change (if h : Bits.value ((front ++ rest).take k) < q + 1 ∧ k ≤
        (front ++ rest).length then _ else none) = _
    simp only [ht, hv, i.isLt, hl, and_self, dite_true]
    change (front ++ rest).drop (destWidth q) = rest at hd
    change (front ++ rest).take (destWidth q) = front at ht
    simp [hd, ht, hv, rest]

/-- Read a prescribed number of records and carry the length in the result. -/
def readMany (read : List Bool → Option (A × List Bool)) :
    (k : Nat) → List Bool → Option (({xs : List A // xs.length = k}) × List Bool)
  | 0, tail => some (⟨[], rfl⟩, tail)
  | k + 1, bs => do
    let (a, rest) ← read bs
    let (as, tail) ← readMany read k rest
    some (⟨a :: as.val, by simp [as.property]⟩, tail)

theorem read_many (put : A → List Bool) (read : List Bool → Option (A × List Bool))
    (inverse : ∀ a rest, read (put a ++ rest) = some (a, rest))
    (xs : List A) (tail : List Bool) :
    readMany read xs.length (xs.flatMap put ++ tail) = some (⟨xs, rfl⟩, tail) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [readMany, List.append_assoc, inverse, ih]

def readVector (read : List Bool → Option (A × List Bool)) (k : Nat)
    (bs : List Bool) : Option (Vector A k × List Bool) := do
  let (xs, tail) ← readMany read k bs
  some (⟨xs.val.toArray, by simp [xs.property]⟩, tail)

theorem read_vector (put : A → List Bool) (read : List Bool → Option (A × List Bool))
    (inverse : ∀ a rest, read (put a ++ rest) = some (a, rest))
    (xs : Vector A k) (tail : List Bool) :
    readVector read k (xs.toList.flatMap put ++ tail) = some (xs, tail) := by
  have h := read_many put read inverse xs.toList tail
  generalize hls : xs.toList = ls at h ⊢
  have hlen : k = ls.length := by
    simpa using congrArg List.length hls
  subst k
  unfold readVector
  rw [h]
  simp
  exact (congrArg List.toArray hls).symm.trans Vector.toArray_toList

def encodeRow : Row q 2 → List Bool
  | .accept => [false, false]
  | .reject => [false, true]
  | .active entries => [true, false] ++ entries.toList.flatMap encodeEntry

def readRow (q : Nat) : List Bool → Option (Row q 2 × List Bool)
  | false :: false :: rest => some (.accept, rest)
  | false :: true :: rest => some (.reject, rest)
  | true :: false :: rest => do
    let (entries, tail) ← readVector (readEntry q) 3 rest
    some (.active entries, tail)
  | _ => none

@[simp] theorem read_row (row : Row q 2) (tail : List Bool) :
    readRow q (encodeRow row ++ tail) = some (row, tail) := by
  cases row with
  | accept => rfl
  | reject => rfl
  | active entries =>
    simp [encodeRow, readRow, read_vector _ _ read_entry]

/-- Version zero, gamma(q+1), q+1 rows, unary n and f, exactly n word bits. -/
def encode (r : Input) : List Bool :=
  false :: (Bits.header r.q ++ r.table.toList.flatMap encodeRow ++
    unary r.n ++ unary r.fuel ++ List.ofFn r.word)

def parse : List Bool → Option Input
  | false :: rest => do
    let (q, rows) ← Bits.readHeader rest 0
    if q ≥ rest.length then none else
      let (table, lengths) ← readVector (readRow q) (q + 1) rows
      let (n, fuelBits) ← readUnary lengths
      let (fuel, word) ← readUnary fuelBits
      if h : word.length = n then
        let cells := word.toArray
        some ⟨q, table, n, fuel, fun i => cells[i.val]'(by simp [cells, h])⟩
      else none
  | _ => none

/-- Presence costs one bit. A present entry adds its destination and
opcode, and a write adds the two-bit symbol. -/
def entryLength : Option (Action q 2) → Nat
  | none => 1
  | some (_, .move _) => destWidth q + 3
  | some (_, .write _) => destWidth q + 5

def rowLength : Row q 2 → Nat
  | .accept | .reject => 2
  | .active entries => 2 + (entries.toList.map entryLength).sum

@[simp] theorem encodeEntry_length (a : Option (Action q 2)) :
    (encodeEntry a).length = entryLength a := by
  rcases a with _ | ⟨dest, stmt⟩
  · rfl
  · cases stmt with
    | move d => cases d <;> simp [encodeEntry, encodeStmt, entryLength, Nat.add_assoc]
    | write b => simp [encodeEntry, encodeStmt, entryLength, Nat.add_assoc]

@[simp] theorem encodeRow_length (r : Row q 2) : (encodeRow r).length = rowLength r := by
  cases r with
  | accept => rfl
  | reject => rfl
  | active entries =>
    simp [encodeRow, rowLength, List.length_flatMap]
    let tail := (entries.toList.map entryLength).sum
    change tail + 1 + 1 = 2 + tail
    omega

theorem table_length (m : Table q 2) :
    (m.toList.flatMap encodeRow).length = (m.toList.map rowLength).sum := by
  simp [List.length_flatMap]

theorem rows_length_lower (xs : List (Row q 2)) : 2 * xs.length ≤ (xs.flatMap encodeRow).length := by
  induction xs with
  | nil => simp
  | cons row rows ih =>
    have hr : 2 ≤ (encodeRow row).length := by cases row <;> simp [encodeRow]
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem encode_length (r : Input) :
    (encode r).length = 1 + (2 * (r.q + 1).log2 + 1) +
      (r.table.toList.map rowLength).sum + (r.n + 1) + (r.fuel + 1) + r.n := by
  simp only [encode, Bits.header, unary, List.length_cons, List.length_append,
    List.length_replicate, List.length_nil, Bits.binary_length, List.length_ofFn, table_length]
  omega

theorem encode_parameters (r : Input) :
    r.q + 1 + r.n + r.fuel ≤ (encode r).length := by
  have h := rows_length_lower r.table.toList
  simp only [Vector.length_toList, table_length] at h
  rw [encode_length]
  omega

theorem parse_encode (r : Input) : parse (encode r) = some r := by
  cases r with
  | mk q table n fuel word =>
    have ht := rows_length_lower table.toList
    simp only [Vector.length_toList] at ht
    have hlim : ¬ q ≥ (Bits.header q ++ table.toList.flatMap encodeRow ++
        unary n ++ unary fuel ++ List.ofFn word).length := by
      simp only [List.length_append]
      omega
    have hg : ¬ q ≥ (Bits.header q ++ (table.toList.flatMap encodeRow ++
        (unary n ++ (unary fuel ++ List.ofFn word)))).length := by
      simpa only [List.append_assoc] using hlim
    have hp : q < (Bits.header q).length +
        ((table.toList.map rowLength).sum +
          ((unary n).length + ((unary fuel).length + n))) := by
      simpa using Nat.lt_of_not_ge hg
    simp [encode, parse, List.append_assoc, Bits.read_header, hp,
      read_vector _ _ read_row]

/-- The final check gives a canonical-input contract independently of
individual parser completeness lemmas. Truncated and trailing data reject. -/
def decode (bs : List Bool) : Option Input := do
  let r ← parse bs
  if encode r = bs then some r else none

@[simp] theorem decode_encode (r : Input) : decode (encode r) = some r := by
  simp [decode, parse_encode]

theorem decode_spec (bs : List Bool) (r : Input) : decode bs = some r ↔ encode r = bs := by
  constructor
  · unfold decode
    cases h : parse bs with
    | none => simp
    | some v =>
      change (if encode v = bs then some v else none) = some r → _
      split
      · next he => intro hs; cases hs; exact he
      · simp
  · rintro rfl
    exact decode_encode r

end NativePost.Request
