import IndexedTableau

namespace CNFHeader

open Cslib.BitString Std.Sat ExecutableCNF

private def skipZeros : List Bool → Nat × List Bool
  | false :: rest =>
    let (k, tail) := skipZeros rest
    (k + 1, tail)
  | bits => (0, bits)

private theorem skipZeros_prefix (k : Nat) (tail : List Bool) :
    skipZeros (List.replicate k false ++ true :: tail) = (k, true :: tail) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, skipZeros, ih]

/-- Recover the declared wire count from the gamma header. -/
def read (bits : List Bool) : Option Nat :=
  let (k, rest) := skipZeros bits
  let word := rest.take (k + 1)
  if word.length = k + 1 then some (binaryValue word - 1) else none

private theorem positiveWord (v : Nat) :
    ∃ tail, binaryWord (v + 1).size (v + 1) = true :: tail := by
  have hp : 0 < (v + 1).size := Nat.lt_size.mpr (by omega)
  have hl := length_binaryWord (Nat.lt_size_self (v + 1))
  have hv := binaryValue_binaryWord (v + 1).size (v + 1)
  cases he : binaryWord (v + 1).size (v + 1) with
  | nil => rw [he, List.length_nil] at hl; omega
  | cons b tail =>
    cases b
    · have hlen : tail.length < (v + 1).size := by
        rw [he, List.length_cons] at hl
        omega
      have hpow := Nat.lt_size.mp hlen
      have heval : binaryValue tail = v + 1 := by
        rw [he] at hv
        exact hv
      have hlt := binaryValue_lt_two_pow tail
      omega
    · exact ⟨tail, rfl⟩

theorem read_gamma (v : Nat) (rest : List Bool) :
    read (gammaHeader v ++ rest) = some v := by
  obtain ⟨tail, htail⟩ := positiveWord v
  have hw := length_binaryWord (Nat.lt_size_self (v + 1))
  have hlen : (true :: tail).length = (v + 1).size - 1 + 1 := by
    have hp : 0 < (v + 1).size := Nat.lt_size.mpr (by omega)
    exact (htail ▸ hw).trans (Nat.sub_add_cancel hp).symm
  have hv : binaryValue (true :: tail) = v + 1 := by
    rw [← htail, binaryValue_binaryWord]
  have hshape : gammaHeader v ++ rest =
      List.replicate ((v + 1).size - 1) false ++ true :: (tail ++ rest) := by
    simp [gammaHeader, htail, List.append_assoc]
  rw [hshape, read, skipZeros_prefix]
  change (if (((true :: tail) ++ rest).take ((v + 1).size - 1 + 1)).length =
    (v + 1).size - 1 + 1 then some
      (binaryValue (((true :: tail) ++ rest).take ((v + 1).size - 1 + 1)) - 1) else none) = some v
  rw [List.take_left' hlen]
  simp [hlen, hv]

/-- Self-describing SAT semantics for the gamma-framed format. -/
def Satisfiable (bits : List Bool) : Prop :=
  ∃ v, read bits = some v ∧ EncodedSat v bits

theorem satisfiable_write (f : CNF (Fin v))
    (h : ∀ c ∈ f.clauses.toList, 1 ≤ c.size ∧ c.size ≤ 3) :
    Satisfiable (writeBits f) ↔ ∃ s, f.Sat s := by
  have hh : read (writeBits f) = some v := read_gamma v _
  constructor
  · rintro ⟨size, hs, hsat⟩
    rw [hh, Option.some.injEq] at hs
    subst size
    exact (encodedSat_write f h).mp hsat
  · intro hsat
    exact ⟨v, hh, (encodedSat_write f h).mpr hsat⟩

/-- Reject unsupported clause sizes before writing a generic formula. -/
def checkedWrite (f : CNF (Fin v)) : Option (List Bool) :=
  if f.clauses.toList.all (fun c => decide (1 ≤ c.size ∧ c.size ≤ 3)) then
    some (writeBits f)
  else none

theorem checkedWrite_some (f : CNF (Fin v)) (bits : List Bool) :
    checkedWrite f = some bits ↔
      (∀ c ∈ f.clauses.toList, 1 ≤ c.size ∧ c.size ≤ 3) ∧ bits = writeBits f := by
  have hh : f.clauses.toList.all (fun c => decide (1 ≤ c.size ∧ c.size ≤ 3)) = true ↔
      ∀ c ∈ f.clauses.toList, 1 ≤ c.size ∧ c.size ≤ 3 := by
    simp only [List.all_eq_true, decide_eq_true_eq]
  unfold checkedWrite
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun he => ⟨hh.mp h, he.symm⟩, fun ⟨_, he⟩ => he.symm⟩
  · rename_i h
    constructor
    · intro he
      cases he
    · rintro ⟨hw, _⟩
      exact (h (hh.mpr hw)).elim

theorem fixedBits_accepts (m : Incidence.BoundedTM0.Table q 2) (n f : Nat) (x : Fin n → Bool) :
    Satisfiable (writeBits (FixedTableauCNF.fixedFormula m n f x)) ↔ TableauCNF.Accepts m n f x :=
  (satisfiable_write _ (fixedWidths m n f x)).trans (FixedTableauCNF.fixedFormula_accepts m n f x)

theorem indexedBits_accepts_at_frontier_order (m : Incidence.BoundedTM0.Table q 2)
    (n f : Nat) (x : Fin n → Bool) :
    (∃ bits, IndexedTableau.machineBits m n f
      (IndexedTableau.frontierNumbering 1 (WritableTransport.Control q f)) x = some bits ∧
      Satisfiable bits) ↔ TableauCNF.Accepts m n f x := by
  rw [IndexedTableau.machineBits_frontier]
  constructor
  · rintro ⟨bits, hbits, hs⟩
    cases Option.some.inj hbits
    exact (fixedBits_accepts m n f x).mp hs
  · intro h
    exact ⟨_, rfl, (fixedBits_accepts m n f x).mpr h⟩

theorem checkedWrite_fixed (m : Incidence.BoundedTM0.Table q 2) (n f : Nat) (x : Fin n → Bool) :
    checkedWrite (FixedTableauCNF.fixedFormula m n f x) =
      some (writeBits (FixedTableauCNF.fixedFormula m n f x)) :=
  (checkedWrite_some _ _).mpr ⟨fixedWidths m n f x, rfl⟩

theorem controls :
    read [false, false] = none ∧ read [false, true] = none ∧
    read [false, true, true] = some 2 ∧
    checkedWrite (CNF.mk #[CNF.Clause.empty] : CNF (Fin 1)) = none := by
  decide

#print axioms read
#print axioms read_gamma
#print axioms satisfiable_write
#print axioms checkedWrite_some
#print axioms fixedBits_accepts
#print axioms indexedBits_accepts_at_frontier_order
#print axioms checkedWrite_fixed
#print axioms controls

end CNFHeader
