module

public import Incidence.NativePost.PostRequest
public import Incidence.NativePost.PostSize

@[expose] public section

namespace NativePost.Request

open Incidence.BoundedTM0 Std.Sat

def Accepts (r : Input) : Prop :=
  ∃ t es, Legal r.table (initial (NativePost.word r.word)) es t ∧
    es.length ≤ r.fuel ∧ status r.table t = .accepted

/-- The symbolic graph depends on the table and numeric shape. The fixed
word only enters the subsequent unit-clause construction. -/
def Input.symbolicCircuit (r : Input) :=
  acceptanceCircuit r.table r.n r.fuel

def fixedBits (r : Input) : List Bool := generateBits r.table r.n r.fuel r.word

def reduce (input : List Bool) : Option (List Bool) := (decode input).map fixedBits

@[simp] theorem reduce_encode (r : Input) : reduce (encode r) = some (fixedBits r) := by
  simp [reduce]

theorem reduce_valid {bits : List Bool} {r : Input} (h : decode bits = some r) :
    reduce bits = some (fixedBits r) ∧ (Bits.Satisfiable (fixedBits r) ↔ Accepts r) :=
  ⟨by simp [reduce, h], generateBits_correct r.table r.word r.fuel⟩

theorem reduce_rejects (bits : List Bool) :
    reduce bits = none ↔ ¬ ∃ r, encode r = bits := by
  cases h : decode bits with
  | none =>
    simp only [reduce, h, Option.map_none, true_iff]
    rintro ⟨r, hr⟩
    have hd := (decode_spec bits r).mpr hr
    rw [h] at hd
    contradiction
  | some r =>
    have he := (decode_spec bits r).mp h
    simp [reduce, h, show ∃ r, encode r = bits from ⟨r, he⟩]

theorem fixed_unique (r : Input) :
    (∃! a, (generate r.table r.n r.fuel r.word).Sat a) ↔ Accepts r :=
  generate_unique r.table r.word r.fuel

theorem decoded_parameters {bits : List Bool} {r : Input} (h : decode bits = some r) :
    r.q + 1 + r.n + r.fuel ≤ bits.length := by
  rw [← (decode_spec bits r).mp h]
  exact encode_parameters r

/-- Explicit polynomial envelope built out of the accepted representation bound.
Replace max(1,n) by L+1 and every other input parameter by L. -/
def vertexEnvelope (L : Nat) : Nat :=
  let w := L + 1 + 2 * L
  L + 1 + (L + 1 + w + w * 3) + L * stepBound L w + decodeBound L w

def outputEnvelope (L : Nat) : Nat :=
  let v := vertexEnvelope L
  (2 * (v + 1) + 1) + 2 * (4 * v + 2) + (8 * v + 1) * (v + 2)

theorem vertex_le_envelope {r : Input} {L : Nat} (h : r.q + 1 + r.n + r.fuel ≤ L) :
    vertexBound r.q r.n r.fuel ≤ vertexEnvelope L := by
  have hq : r.q ≤ L := by omega
  have hn : r.n ≤ L := by omega
  have hf : r.fuel ≤ L := by omega
  have hw : width r.n r.fuel ≤ L + 1 + 2 * L := by
    have hm : max 1 r.n ≤ L + 1 := max_le (by omega) (by omega)
    unfold width
    omega
  unfold vertexBound vertexEnvelope stepBound decodeBound
  dsimp only
  gcongr

theorem size_encoded {bits : List Bool} {r : Input} (h : decode bits = some r) :
    (fixedBits r).length ≤ outputEnvelope bits.length := by
  have hv := vertex_le_envelope (decoded_parameters h)
  refine (bit_bound r.table r.n r.fuel r.word).trans ?_
  dsimp only [outputEnvelope]
  gcongr

theorem reduces_encoded {bits out : List Bool} (h : reduce bits = some out) :
    ∃ r, encode r = bits ∧ (Bits.Satisfiable out ↔ Accepts r) ∧
      out.length ≤ outputEnvelope bits.length := by
  cases hd : decode bits with
  | none => simp [reduce, hd] at h
  | some r =>
    have he : fixedBits r = out := by simpa [reduce, hd] using h
    exact ⟨r, (decode_spec bits r).mp hd, he ▸ (reduce_valid hd).2, he ▸ size_encoded hd⟩

theorem writer_contract (f : CNF (Fin v)) :
    Bits.checkedWrite f = some bits ↔ bits = Bits.write f ∧
      ∀ c ∈ f.clauses.toList, 1 ≤ c.size ∧ c.size ≤ 3 := by
  unfold Bits.checkedWrite
  have hw : (f.clauses.all fun c => decide (1 ≤ c.size) && decide (c.size ≤ 3)) = true ↔
      ∀ c ∈ f.clauses.toList, 1 ≤ c.size ∧ c.size ≤ 3 := by
    change (f.clauses.toList.toArray.all _) = true ↔ _
    simp only [List.all_toArray, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  split
  · next h => rw [Option.some.injEq, and_iff_left (hw.mp h)]; exact eq_comm
  · next h => simp only [reduceCtorEq, mt hw.mpr h, and_false]

#print axioms encode
#print axioms decode
#print axioms decode_spec
#print axioms encode_parameters
#print axioms reduce
#print axioms reduces_encoded
#print axioms fixed_unique
#print axioms writer_contract

end NativePost.Request
