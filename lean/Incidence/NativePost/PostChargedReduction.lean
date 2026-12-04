module

public import Incidence.NativePost.PostCNFCost
public import Incidence.NativePost.PostWriteCost

@[expose] public section

namespace NativePost.Request

open Incidence.Instrumentation

structure Observed (c : EventObserver CNFCost.Event) (w : EventObserver WriteCost.Event) where
  bits : List Bool
  cnf : c.State
  writer : w.State

/-- The graph is the accepted length-indexed circuit. The workers construct
clauses and write bits without an intermediate clause-array conversion. -/
def runObserved (c : EventObserver CNFCost.Event) (w : EventObserver WriteCost.Event)
    (r : Input) : Observed c w :=
  let C := r.symbolicCircuit
  let cnf := CNFCost.run c C r.word
  let stream := WriteCost.runClauses w cnf.1
  ⟨stream.1, cnf.2, stream.2⟩

theorem bits_erasure (c : EventObserver CNFCost.Event) (w : EventObserver WriteCost.Event)
    (r : Input) : (runObserved c w r).bits = fixedBits r := by
  unfold runObserved
  dsimp only
  rw [CNFCost.erasure]
  exact WriteCost.erasure w (generate r.table r.n r.fuel r.word)

def reduceObserved (c : EventObserver CNFCost.Event) (w : EventObserver WriteCost.Event)
    (bits : List Bool) : Option (Observed c w) :=
  (decode bits).map (runObserved c w)

theorem observed_erasure (c : EventObserver CNFCost.Event) (w : EventObserver WriteCost.Event)
    (bits : List Bool) : (reduceObserved c w bits).map Observed.bits = reduce bits := by
  cases h : decode bits <;> simp [reduceObserved, reduce, h, bits_erasure]

def cnfEnvelope (L : Nat) : Nat := CNFCost.envelope (vertexEnvelope L)

theorem charged_suffix_bound {bs : List Bool} {r : Input} (h : decode bs = some r) :
    let out := runObserved CNFCost.counter WriteCost.counter r
    out.cnf ≤ cnfEnvelope bs.length ∧ out.writer ≤ 3 * outputEnvelope bs.length := by
  let C := r.symbolicCircuit
  have hv := (vertex_bound r.table r.n r.fuel).trans (vertex_le_envelope (decoded_parameters h))
  constructor
  · change (CNFCost.run CNFCost.counter C r.word).2 ≤ _
    apply (CNFCost.charge_bound C r.word).trans
    unfold cnfEnvelope CNFCost.envelope
    gcongr
  · change (WriteCost.runClauses WriteCost.counter (CNFCost.run CNFCost.counter C r.word).1).2 ≤ _
    rw [CNFCost.erasure]
    exact (WriteCost.charge_le_bits (generate r.table r.n r.fuel r.word)).trans
      (Nat.mul_le_mul_left 3 (size_encoded h))

theorem observed_valid {bs : List Bool} {r : Input} (h : decode bs = some r) :
    let out := runObserved CNFCost.counter WriteCost.counter r
    reduceObserved CNFCost.counter WriteCost.counter bs = some out ∧
      (Bits.Satisfiable out.bits ↔ Accepts r) := by
  simp [reduceObserved, h, bits_erasure, (reduce_valid h).2]

#print axioms reduceObserved
#print axioms observed_erasure
#print axioms charged_suffix_bound
#print axioms observed_valid

end NativePost.Request
