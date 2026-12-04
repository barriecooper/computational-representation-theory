module

public import Incidence.NativePost.PostRequest

@[expose] public section

namespace NativePost.Request.ParseCost

open Incidence.BoundedTM0 Turing

/-- Bound and charge for a worker, including on failure. Proofs are erased.
Sequential branches add only the charge of the branch actually taken. -/
structure Meter (budget : Nat) (A : Type) where
  result : A
  charge : Nat
  bounded : charge ≤ budget

def Meter.widen (x : Meter a A) (h : a ≤ b) : Meter b A :=
  ⟨x.result, x.charge, x.bounded.trans h⟩

def Meter.pay (n : Nat) (a : A) : Meter n A := ⟨a, n, le_rfl⟩

def Meter.then (x : Meter a A) (f : A → Meter b B) : Meter (a + b) B :=
  let y := f x.result
  ⟨y.result, x.charge + y.charge, Nat.add_le_add x.bounded y.bounded⟩

def Meter.map (x : Meter a A) (f : A → B) : Meter a B :=
  ⟨f x.result, x.charge, x.bounded⟩

def Meter.bind (x : Meter a (Option A)) (f : A → Meter b (Option B)) : Meter (a + b) (Option B) :=
  match x.result with
  | none => (x.map fun _ => none).widen (by omega)
  | some v =>
    let y := f v
    ⟨y.result, x.charge + y.charge, Nat.add_le_add x.bounded y.bounded⟩

@[simp] theorem Meter.result_widen (x : Meter a A) (h : a ≤ b) : (x.widen h).result = x.result := rfl
@[simp] theorem Meter.result_pay (n : Nat) (x : A) : (Meter.pay n x).result = x := rfl
@[simp] theorem Meter.result_then (x : Meter a A) (f : A → Meter b B) :
    (x.then f).result = (f x.result).result := rfl
@[simp] theorem Meter.result_map (x : Meter a A) (f : A → B) : (x.map f).result = f x.result := rfl
@[simp] theorem Meter.result_bind (x : Meter a (Option A)) (f : A → Meter b (Option B)) :
    (x.bind f).result = x.result.bind fun a => (f a).result := by
  unfold Meter.bind
  split <;> simp_all

/-- A cursor certifies that every suffix is within the same request extent. -/
abbrev Cursor (L : Nat) := { bs : List Bool // bs.length ≤ L }

def Cursor.drop {L : Nat} (bs : Cursor L) (n : Nat) : Cursor L :=
  ⟨bs.val.drop n, by have h := bs.property; simp; omega⟩

abbrev Reader (L b : Nat) (A : Type) :=
  Cursor L → Meter b (Option (A × Cursor L))

def eraseRead (x : Option (A × Cursor L)) : Option (A × List Bool) :=
  x.map fun (a, rest) => (a, rest.val)

def unaryCore : (bs : List Bool) →
    Meter (2 * (bs.length + 1)) (Option (Nat × Cursor bs.length))
  | [] => (Meter.pay 1 none).widen (by decide)
  | false :: rest => (Meter.pay 1 (some (0, ⟨rest, by simp⟩))).widen (by simp; omega)
  | true :: rest =>
    let x := Meter.pay 2 () |>.then fun _ => unaryCore rest
    (x.map (Option.map fun (n, tail) => (n + 1, ⟨tail.val, by
      have h := tail.property
      simp
      omega⟩))).widen (by simp; omega)

theorem unaryCore_erases (bs : List Bool) :
    eraseRead (unaryCore bs).result = readUnary bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · rfl
    · cases h : (unaryCore bs).result with
      | none => simp [eraseRead, h] at ih; simp [unaryCore, eraseRead, h, readUnary, ← ih]
      | some v => simp [eraseRead, h] at ih; simp [unaryCore, eraseRead, h, readUnary, ← ih]

def unary (bs : Cursor L) : Meter (2 * (L + 1)) (Option (Nat × Cursor L)) :=
  ((unaryCore bs.val).map (Option.map fun (n, rest) =>
    (n, ⟨rest.val, rest.property.trans bs.property⟩))).widen (by have := bs.property; omega)

@[simp] theorem unary_erases (bs : Cursor L) : eraseRead (unary bs).result = readUnary bs.val := by
  rw [← unaryCore_erases]
  unfold unary eraseRead
  cases h : (unaryCore bs.val).result <;> simp [h]

/-- Terminal gamma checking pays for the length scan. After the guard, taking,
decoding and dropping the suffix field pays a separate extent charge. The word
operation for the power of two uses an exponent bounded by the remaining length. -/
def headerCore : (bs : List Bool) → (k : Nat) →
    Meter (10 * (bs.length + 1)) (Option (Nat × Cursor bs.length))
  | [], _ => (Meter.pay 1 none).widen (by decide)
  | false :: rest, k =>
    let x := Meter.pay 2 () |>.then fun _ => headerCore rest (k + 1)
    (x.map (Option.map fun (n, tail) => (n, ⟨tail.val, by
      have h := tail.property
      simp
      omega⟩))).widen (by simp; omega)
  | true :: rest, k =>
    let size := rest.length
    let scan := Meter.pay (size + 2) size
    (scan.then fun size =>
      if k ≤ size then
        Meter.pay (6 * (rest.length + 1))
          (some (2^k + Bits.value (rest.take k) - 1,
            ⟨rest.drop k, by simp; omega⟩))
      else (Meter.pay 1 none).widen (by omega)).widen (by simp; omega)

theorem headerCore_erases (bs : List Bool) (k : Nat) :
    eraseRead (headerCore bs k).result = Bits.readHeader bs k := by
  induction bs generalizing k with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · specialize ih (k+1)
      cases h : (headerCore bs (k+1)).result with
      | none => simp [eraseRead, h] at ih; simp [headerCore, eraseRead, h, Bits.readHeader, ← ih]
      | some v => simp [eraseRead, h] at ih; simp [headerCore, eraseRead, h, Bits.readHeader, ← ih]
    · by_cases h : k ≤ bs.length <;> simp [headerCore, eraseRead, Bits.readHeader, h]

def header (bs : Cursor L) : Meter (10 * (L + 1)) (Option (Nat × Cursor L)) :=
  ((headerCore bs.val 0).map (Option.map fun (n, rest) =>
    (n, ⟨rest.val, rest.property.trans bs.property⟩))).widen (by have := bs.property; omega)

@[simp] theorem header_erases (bs : Cursor L) : eraseRead (header bs).result = Bits.readHeader bs.val 0 := by
  rw [← headerCore_erases]
  unfold header eraseRead
  cases h : (headerCore bs.val 0).result <;> simp [h]

theorem stmt_tail (bs : List Bool) (a : TM0.Stmt Symbol) (tail : List Bool)
    (h : readStmt bs = some (a, tail)) : tail.length ≤ bs.length := by
  unfold readStmt at h
  split at h <;> simp_all <;> omega

def stmt (bs : Cursor L) : Meter 8 (Option (TM0.Stmt Symbol × Cursor L)) :=
  Meter.pay 8 (match h : readStmt bs.val with
    | none => none
    | some (a, tail) => some (a, ⟨tail, (stmt_tail _ _ _ h).trans bs.property⟩))

@[simp] theorem stmt_erases (bs : Cursor L) : eraseRead (stmt bs).result = readStmt bs.val := by
  unfold stmt
  split <;> simp_all [eraseRead]

/-- Length scan and destination take/value are prepaid separately from the drop
and opcode branch. Each list primitive works on a suffix of size at most L. -/
def entry (q : Nat) (bs : Cursor L) : Meter (16 * (L + 1)) (Option (Option (Action q 2) × Cursor L)) :=
  match he : bs.val with
  | [] => (Meter.pay 1 none).widen (by omega)
  | false :: rest =>
    (Meter.pay 1 (some (none, ⟨rest, by have h := bs.property; simp [he] at h; omega⟩))).widen (by omega)
  | true :: rest =>
    let k := destWidth q
    let view : Cursor L := ⟨rest, by have h := bs.property; simp [he] at h; omega⟩
    let i := Bits.value (view.val.take k)
    let scan := Meter.pay (5 * (L + 1)) ()
    (scan.then fun _ =>
      if h : i < q+1 ∧ k ≤ view.val.length then
        (Meter.pay (L + 1) (view.drop k)).then fun tail =>
          (stmt tail).map (Option.map fun (a, endBits) => (some (⟨i, h.1⟩, a), endBits))
      else (Meter.pay 1 none).widen (by show 1 ≤ L + 1 + 8; omega)).widen
      (show 5 * (L + 1) + (L + 1 + 8) ≤ 16 * (L + 1) by omega)

@[simp] theorem entry_erases (q : Nat) (bs : Cursor L) : eraseRead (entry q bs).result = readEntry q bs.val := by
  rcases bs with ⟨bs, h⟩
  cases bs with
  | nil => rfl
  | cons b rest =>
    cases b
    · rfl
    · simp only [entry, Meter.result_widen, Meter.result_then, readEntry]
      split
      ·
        simp only [eraseRead, Cursor.drop]
        have hs := stmt_erases (L := L) ⟨rest.drop (destWidth q), by
          simp at h ⊢; omega⟩
        cases v : (stmt (L := L) ⟨rest.drop (destWidth q), by
          simp at h ⊢; omega⟩).result <;>
          simp [eraseRead, v] at hs <;> simp [v, ← hs]
      · rfl


def many (reader : Reader L b A) :
    (k : Nat) → Reader L ((k + 1) * (b + 2)) {xs : List A // xs.length = k}
  | 0, bs => (Meter.pay 1 (some (⟨[], rfl⟩, bs))).widen (by simp)
  | k+1, bs =>
    ((reader bs).bind fun (a, rest) =>
      ((many reader k rest).map (Option.map fun (as, tail) =>
        (⟨a :: as.val, by simp [as.property]⟩, tail))).then fun result => Meter.pay 1 result
    ).widen (by rw [Nat.succ_mul (k + 1)]; omega)

theorem many_erases (reader : Reader L b A)
    (base : List Bool → Option (A × List Bool))
    (he : ∀ bs, eraseRead (reader bs).result = base bs.val)
    (k : Nat) (bs : Cursor L) :
    eraseRead (many reader k bs).result = readMany base k bs.val := by
  induction k generalizing bs with
  | zero => rfl
  | succ k ih =>
    have h := he bs
    cases hr : (reader bs).result with
    | none =>
      simp only [eraseRead, hr, Option.map_none] at h
      simp [many, hr, readMany, h.symm, eraseRead]
    | some pair =>
      rcases pair with ⟨a, rest⟩
      simp only [eraseRead, hr, Option.map_some] at h
      have ht := ih rest
      cases hv : (many reader k rest).result with
      | none =>
        simp only [eraseRead, hv, Option.map_none] at ht
        simp [many, hr, hv, readMany, h.symm, ht.symm, eraseRead]
      | some next =>
        rcases next with ⟨xs, tail⟩
        simp only [eraseRead, hv, Option.map_some] at ht
        simp [many, hr, hv, readMany, h.symm, ht.symm, eraseRead]

def vectorBudget (k b : Nat) : Nat := (k + 1) * (b + 2) + (k + 1)

def vector (reader : Reader L b A) (k : Nat) : Reader L (vectorBudget k b) (Vector A k) :=
  fun bs => (many reader k bs).bind fun (xs, rest) =>
    Meter.pay (k + 1) (some (⟨xs.val.toArray, by simp [xs.property]⟩, rest))

theorem vector_erases (reader : Reader L b A)
    (base : List Bool → Option (A × List Bool))
    (he : ∀ bs, eraseRead (reader bs).result = base bs.val)
    (k : Nat) (bs : Cursor L) :
    eraseRead (vector reader k bs).result = readVector base k bs.val := by
  have h := many_erases reader base he k bs
  cases hr : (many reader k bs).result <;> simp [eraseRead, hr] at h <;>
    simp [vector, readVector, hr, h.symm, eraseRead]

def rowBudget (L : Nat) := vectorBudget 3 (16 * (L + 1)) + 2

def row (q : Nat) (bs : Cursor L) : Meter (rowBudget L) (Option (Row q 2 × Cursor L)) :=
  match h : bs.val with
  | false :: false :: rest =>
    (Meter.pay 2 (some (.accept, ⟨rest, by have ht := bs.property; simp [h] at ht; omega⟩))).widen
      (by simp [rowBudget])
  | false :: true :: rest =>
    (Meter.pay 2 (some (.reject, ⟨rest, by have ht := bs.property; simp [h] at ht; omega⟩))).widen
      (by simp [rowBudget])
  | true :: false :: rest =>
    let suffix : Cursor L := ⟨rest, by have ht := bs.property; simp [h] at ht; omega⟩
    ((vector (entry q) 3 suffix).map (Option.map fun (as, tail) =>
      (Row.active as, tail))).then fun result => Meter.pay 2 result
  | _ => (Meter.pay 2 none).widen (by simp [rowBudget])

@[simp] theorem row_erases (q : Nat) (bs : Cursor L) : eraseRead (row q bs).result = readRow q bs.val := by
  rcases bs with ⟨bs, hb⟩
  cases bs with
  | nil => rfl
  | cons a bs =>
    cases bs with
    | nil => cases a <;> rfl
    | cons b rest =>
      cases a <;> cases b
      · rfl
      · rfl
      · let suffix : Cursor L := ⟨rest, by simp at hb; omega⟩
        have hv := vector_erases (entry q) (readEntry q) (entry_erases q) 3 suffix
        change eraseRead ((vector (entry q) 3 suffix).result.map
          (fun (as, tail) => (Row.active as, tail))) = _
        cases hr : (vector (entry q) 3 suffix).result <;>
          simp [eraseRead, hr, suffix] at hv <;> simp [eraseRead, readRow, hv.symm]
      · rfl

def lengths (q : Nat) (table : Table q 2) (bs : Cursor L) :
    Meter (2 * (L + 1) + (2 * (L + 1) + (L + 1 + (L + 1)))) (Option Input) :=
  (unary bs).bind fun (n, rest) =>
    (unary rest).bind fun (fuel, tail) =>
      (Meter.pay (L + 1) ()).then fun _ =>
        if h : tail.val.length = n then
          let cells := tail.val.toArray
          Meter.pay (L + 1) (some ⟨q, table, n, fuel, fun i => cells[i.val]'(by
            simp [cells, h])⟩)
        else (Meter.pay 1 none).widen (by omega)

theorem lengths_erases (q : Nat) (table : Table q 2) (bs : Cursor L) :
    (lengths q table bs).result = (do
      let (n, rest) ← readUnary bs.val
      let (fuel, word) ← readUnary rest
      if h : word.length = n then
        let cells := word.toArray
        some ⟨q, table, n, fuel, fun i => cells[i.val]'(by simp [cells, h])⟩
      else none) := by
  have h := unary_erases bs
  cases h0 : (unary bs).result with
  | none =>
    simp [eraseRead, h0] at h
    simp [lengths, h0, h.symm]
  | some p =>
    rcases p with ⟨n, rest⟩
    simp [eraseRead, h0] at h
    have h1 := unary_erases rest
    cases h2 : (unary rest).result with
    | none =>
      simp [eraseRead, h2] at h1
      simp [lengths, h0, h2, h.symm, h1.symm]
    | some p =>
      rcases p with ⟨fuel, tail⟩
      simp [eraseRead, h2] at h1
      simp [lengths, h0, h2, h.symm, h1.symm]
      split <;> rfl

def bodyBudget (L : Nat) :=
  vectorBudget L (rowBudget L) + (2 * (L + 1) + (2 * (L + 1) + (L + 1 + (L + 1))))

def body (q : Nat) (rows : Cursor L) (hk : q + 1 ≤ L) : Meter (bodyBudget L) (Option Input) :=
  (((vector (row q) (q + 1) rows).bind fun (m, tail) => lengths q m tail)).widen (by
    have hm := Nat.mul_le_mul_right (rowBudget L + 2) (Nat.add_le_add_right hk 1)
    unfold bodyBudget vectorBudget
    omega)

theorem body_erases (q : Nat) (rows : Cursor L) (hk : q + 1 ≤ L) :
    (body q rows hk).result = (do
      let (table, lengths) ← readVector (readRow q) (q+1) rows.val
      let (n, fuelBits) ← readUnary lengths
      let (fuel, word) ← readUnary fuelBits
      if h : word.length = n then
        let cells := word.toArray
        some ⟨q, table, n, fuel, fun i => cells[i.val]'(by simp [cells, h])⟩
      else none) := by
  have h := vector_erases (row q) (readRow q) (row_erases q) (q + 1) rows
  simp only [body, Meter.result_widen, Meter.result_bind]
  cases hr : (vector (row q) (q + 1) rows).result with
  | none => simp [eraseRead, hr] at h; simp [h.symm]
  | some p =>
    rcases p with ⟨table, tail⟩
    simp [eraseRead, hr] at h
    simp [h.symm, lengths_erases]

def parseBudget (L : Nat) := 1 + (10 * (L + 1) + (L + 1 + bodyBudget L))

def afterHeader (rest : List Bool) (q : Nat) (rows : Cursor (rest.length + 1)) :
    Meter (rest.length + 1 + 1 + bodyBudget (rest.length + 1)) (Option Input) :=
  (Meter.pay (rest.length + 1 + 1) ()).then fun _ =>
    if h : q ≥ rest.length then (Meter.pay 1 none).widen (by simp [bodyBudget]; omega)
    else body q rows (by omega)

def versionZero (rest : List Bool) : Meter (parseBudget (rest.length + 1)) (Option Input) :=
  (Meter.pay 1 ()).then fun _ =>
    (header ⟨rest, Nat.le_succ _⟩).bind fun (q, rows) => afterHeader rest q rows

theorem versionZero_erases (rest : List Bool) :
    (versionZero rest).result = Request.parse (false :: rest) := by
  let input : Cursor (rest.length+1) := ⟨rest, Nat.le_succ _⟩
  have h := header_erases input
  simp only [versionZero, Meter.result_then, Meter.result_bind, Request.parse]
  change ((header input).result.bind _) = _
  cases hh : (header input).result with
  | none =>
    simp only [eraseRead, hh, Option.map_none] at h
    change none = (Bits.readHeader rest 0).bind _
    rw [← h]
    rfl
  | some pair =>
    rcases pair with ⟨q, rows⟩
    simp only [eraseRead, hh, Option.map_some] at h
    change (afterHeader rest q rows).result = (Bits.readHeader rest 0).bind _
    rw [← h]
    by_cases hg : q ≥ rest.length
    · simp [afterHeader, hg]
    · simp [afterHeader, hg, body_erases]

def parse (bs : List Bool) : Meter (parseBudget bs.length) (Option Input) :=
  match bs with
  | false :: rest => versionZero rest
  | _ => (Meter.pay 1 none).widen (by simp [parseBudget])

theorem parse_erases : (bs : List Bool) → (parse bs).result = Request.parse bs
  | [] => rfl
  | true :: _ => rfl
  | false :: rest => versionZero_erases rest

/-- A paid row at a known state-count bound. Active rows have exactly three
entries, each with at most one fixed-width binary word. The prepaid amount
includes the row's local concatenations and copying its prefix onto the suffix. -/
def emitRows (L : Nat) : (rows : List (Row q 2)) → List Bool →
    Meter ((rows.length + 1) * (50 * (L + 1))) (List Bool)
  | [], tail => (Meter.pay 0 tail).widen (Nat.zero_le _)
  | row :: rows, tail =>
    ((emitRows L rows tail).then fun rest =>
      match row with
      | .accept => (Meter.pay 4 (false :: false :: rest)).widen (by omega)
      | .reject => (Meter.pay 4 (false :: true :: rest)).widen (by omega)
      | .active entries => Meter.pay (50 * (L + 1)) (encodeRow (.active entries) ++ rest)
    ).widen (by simp [Nat.succ_mul])

@[simp] theorem emitRows_erases (L : Nat) (rows : List (Row q 2)) (tail : List Bool) :
    (emitRows L rows tail).result = rows.flatMap encodeRow ++ tail := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    cases row <;> simp [emitRows, encodeRow, ih, List.append_assoc]

def encodeBudget (L : Nat) := 10 * (L + 1) + ((L + 1) * (50 * (L + 1)) + 20 * (L + 1))

def encodeWithin (r : Input) (h : r.q + 1 + r.n + r.fuel ≤ L) : Meter (encodeBudget L) (List Bool) :=
  (Meter.pay (10 * (L + 1)) (Request.unary r.n ++ Request.unary r.fuel ++ List.ofFn r.word)).then fun tail =>
    ((emitRows L r.table.toList tail).then fun rows =>
      Meter.pay (20 * (L + 1)) (false :: (Bits.header r.q ++ rows))).widen (by
        have hk : r.table.toList.length + 1 ≤ L + 1 := by simp; omega
        have hm := Nat.mul_le_mul_right (50 * (L + 1)) hk
        omega)

@[simp] theorem encodeWithin_erases (r : Input) (h : r.q + 1 + r.n + r.fuel ≤ L) :
    (encodeWithin r h).result = encode r := by
  simp [encodeWithin, encode, List.append_assoc]

/-- Equality visits paired cells until the first disagreement or end marker. -/
def same : (reference : List Bool) → List Bool → Meter (reference.length + 1) Bool
  | [], candidate => Meter.pay 1 candidate.isEmpty
  | _ :: _, [] => (Meter.pay 1 false).widen (by simp)
  | a :: as, b :: bs =>
    if a == b then ((same as bs).then fun sameTail => Meter.pay 1 sameTail).widen (by simp)
    else (Meter.pay 1 false).widen (by simp)

@[simp] theorem same_erases (a b : List Bool) : (same a b).result = decide (a = b) := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons head tail ih =>
    cases b with
    | nil => rfl
    | cons b bs =>
      by_cases h : head = b <;> simp [same, h, ih]

def decodeBudget (L : Nat) := parseBudget L + (L + 1 + (encodeBudget L + (L + 1)))

/-- Charge the guard even when it rejects. A canonical stream necessarily
passes the guard, so the additional check changes no result. -/
def decode (bs : List Bool) : Meter (decodeBudget bs.length) (Option Input) :=
  (parse bs).bind fun r =>
    (Meter.pay (bs.length + 1) ()).then fun _ =>
      if h : r.q + 1 + r.n + r.fuel ≤ bs.length then
        (encodeWithin r h).then fun encoded =>
          (same bs encoded).map fun identical => if identical then some r else none
      else (Meter.pay 0 none).widen (Nat.zero_le _)

theorem decode_erases (bs : List Bool) : (decode bs).result = Request.decode bs := by
  unfold decode Request.decode
  simp only [Meter.result_bind, parse_erases]
  cases h : Request.parse bs with
  | none => rfl
  | some r =>
    have shape : encode r = bs → r.q + 1 + r.n + r.fuel ≤ bs.length := fun he =>
      he ▸ encode_parameters r
    by_cases hfit : r.q + 1 + r.n + r.fuel ≤ bs.length
    · simp [hfit, eq_comm]
    · have hn : encode r ≠ bs := fun he => hfit (shape he)
      simp [hfit, hn]

theorem decode_charge_bound (bs : List Bool) : (decode bs).charge ≤ decodeBudget bs.length :=
  (decode bs).bounded

#print axioms decode
#print axioms decode_erases
#print axioms decode_charge_bound

end NativePost.Request.ParseCost
