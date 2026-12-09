module

public import CRT.Algebraic.Affine.Boundary
public import CRT.Machines.NativePost.Bits

@[expose] public section

namespace Incidence.AffineSummary

open NativePost.Bits

def Summary.records (s : Summary k) : List (Fin k × Bool) :=
  s.rows.toList.map fun p => (p.root, p.offset)

@[simp] theorem Summary.records_length (s : Summary k) : s.records.length = k := by
  simp [Summary.records]

/-- External arity, one presence bit, then offset and fixed-width root per slot. -/
def encode : Option (Summary k) → List Bool
  | none => [false]
  | some s => true :: s.records.flatMap literal

theorem encode_size (s : Summary k) :
    (encode (some s)).length = 1 + k * (indexWidth k + 1) := by
  have h (ls : List (Fin k × Bool)) :
      (ls.flatMap literal).length = ls.length * (indexWidth k + 1) := by
    induction ls with
    | nil => simp
    | cons l ls ih =>
      simp [literal, ih, Nat.add_mul, Nat.add_comm, Nat.add_assoc]
  simp [encode, h, Nat.add_comm]

def decode (k : Nat) : List Bool → Option (Option (Summary k))
  | [false] => some none
  | true :: bits =>
    match readLiterals k k bits with
    | none => none
    | some (ls, tail) =>
      if h : ls.length = k ∧ tail = [] then
        let rows : Vector (Slot k) k :=
          ⟨(ls.map fun p => (⟨p.1, p.2⟩ : Slot k)).toArray, by simp [h.1]⟩
        let good : Fin k → Bool := fun i =>
          let r := rows[i.val].root
          rows[r.val].root == r && !rows[r.val].offset
        if hc : (List.finRange k).all good = true then
          some (some ⟨rows, fun i => by
            have hgood := (List.all_eq_true.mp hc) i (by simp)
            simpa [good] using hgood⟩)
        else none
      else none
  | _ => none

private theorem records_to_rows (s : Summary k)
    :
    (⟨(s.records.map fun p => (⟨p.1, p.2⟩ : Slot k)).toArray, by simp⟩ :
      Vector (Slot k) k) = s.rows := by
  apply Vector.toList_inj.mp
  simp [Summary.records, List.map_map, Function.comp_def]

theorem decode_encode (s : Option (Summary k)) : decode k (encode s) = some s := by
  cases s with
  | none => rfl
  | some s =>
    have read : readLiterals k k (s.records.flatMap literal) = some (s.records, []) := by
      simpa using read_literals s.records []
    simp only [encode, decode, read]
    split
    · rename_i h
      simp only [records_to_rows s]
      have good : (List.finRange k).all (fun i =>
          let r := s.rows[i.val].root
          s.rows[r.val].root == r && !s.rows[r.val].offset) = true := by
        apply List.all_eq_true.mpr
        intro i _
        have hn := s.normalized i
        simpa using hn
      simp [good]
    · rename_i h
      exact False.elim (h ⟨s.records_length, trivial⟩)

#print axioms encode_size
#print axioms decode_encode

end Incidence.AffineSummary
