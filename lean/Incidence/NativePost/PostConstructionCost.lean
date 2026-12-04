module

public import Incidence.NativePost.PostParseCost
public import Incidence.NativePost.PostGraphCost
public import Incidence.NativePost.PostChargedReduction

@[expose] public section

namespace NativePost.Request

open Incidence.BooleanCircuit

structure Construction where
  output : Option (List Bool)
  parsing : Nat
  graph : Nat
  clauses : Nat
  writing : Nat
  deriving Repr

def Construction.charge (r : Construction) : Nat :=
  r.parsing + r.graph + r.clauses + r.writing

/-- Use the same clause and bit workers on the result of the charged builder. -/
def finishCircuit (x : Fin n → Bool) (C : Σ v, Circuit n v) :
    Observed CNFCost.counter WriteCost.counter :=
  let clauses := CNFCost.run CNFCost.counter C.2 x
  let written := WriteCost.runClauses WriteCost.counter clauses.1
  ⟨written.1, clauses.2, written.2⟩

def construct (bits : List Bool) : Construction :=
  let parsed := ParseCost.decode bits
  match parsed.result with
  | none => ⟨none, parsed.charge, 0, 0, 0⟩
  | some r =>
    let built := GraphCost.run r.table r.n r.fuel
    let out := finishCircuit r.word built.1
    ⟨some out.bits, parsed.charge, built.2, out.cnf, out.writer⟩

private theorem finishCircuit_eq (r : Input) :
    finishCircuit r.word (GraphCost.run r.table r.n r.fuel).1 =
      runObserved CNFCost.counter WriteCost.counter r := by
  rw [GraphCost.erasure]
  rfl

theorem construct_erases (bits : List Bool) : (construct bits).output = reduce bits := by
  unfold construct reduce
  simp only [ParseCost.decode_erases]
  cases h : decode bits with
  | none => rfl
  | some r =>
    change some (finishCircuit r.word (GraphCost.run r.table r.n r.fuel).1).bits = _
    rw [finishCircuit_eq, bits_erasure]
    rfl

/-- A polynomial in request bits for the four source-model workers. -/
def constructionBudget (L : Nat) : Nat :=
  ParseCost.decodeBudget L +
    GraphCost.graphBudget L L L (L + 1 + 2*L) (vertexEnvelope L) +
    cnfEnvelope L + 3 * outputEnvelope L

theorem graph_bound_encoded {bits : List Bool} {r : Input} (h : decode bits = some r) :
    (GraphCost.run r.table r.n r.fuel).2 ≤
      GraphCost.graphBudget bits.length bits.length bits.length
        (bits.length + 1 + 2 * bits.length) (vertexEnvelope bits.length) := by
  have hp := decoded_parameters h
  have hq : r.q ≤ bits.length := by omega
  have hn : r.n ≤ bits.length := by omega
  have hf : r.fuel ≤ bits.length := by omega
  have hv := vertex_le_envelope hp
  have hw : width r.n r.fuel ≤ bits.length + 1 + 2 * bits.length := by
    have hh : max 1 r.n ≤ bits.length + 1 := max_le (by omega) (by omega)
    unfold width
    omega
  apply (GraphCost.charge_bound r.table r.n r.fuel).trans
  unfold GraphCost.graphBudget GraphCost.initBudget GraphCost.stepBudget
    GraphCost.decoderBudget GraphCost.decodeSetup GraphCost.phaseBudget
    GraphCost.phaseScale Net.lowerBatchBudget
  gcongr

theorem construct_bound (bits : List Bool) :
    (construct bits).charge ≤ constructionBudget bits.length := by
  have hp := ParseCost.decode_charge_bound bits
  unfold construct
  simp only [ParseCost.decode_erases]
  cases h : decode bits with
  | none =>
    change (ParseCost.decode bits).charge ≤ _
    exact hp.trans (by unfold constructionBudget; omega)
  | some r =>
    let G := GraphCost.run r.table r.n r.fuel
    change (ParseCost.decode bits).charge + G.2 + (finishCircuit r.word G.1).cnf +
      (finishCircuit r.word G.1).writer ≤ _
    rw [finishCircuit_eq]
    obtain ⟨hc, hw⟩ := charged_suffix_bound h
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hp (graph_bound_encoded h)) hc) hw

theorem construct_valid {bits : List Bool} {r : Input} (h : decode bits = some r) :
    (construct bits).output = some (fixedBits r) ∧
      (Bits.Satisfiable (fixedBits r) ↔ Accepts r) := by
  rw [construct_erases]
  exact reduce_valid h

#print axioms construct
#print axioms construct_erases
#print axioms construct_bound
#print axioms construct_valid

end NativePost.Request
