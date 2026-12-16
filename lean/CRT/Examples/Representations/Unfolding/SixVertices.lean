module

public import CRT.Execution.Observers.EventResources
public import CRT.Foundations.DAG.Intrinsic
public import Mathlib.Algebra.BigOperators.Fin

/-! # Two certificates for the same shared computation -/

@[expose] public section

namespace Incidence.OperandDAG.Six

inductive Op where
  | add
  | mul

/-- Vertices in order are x, y, u=x+y, v=u*u, w=v+u and the unused d=x*y. -/
def node (v : Fin 6) : OperandNode (Fin 6) Empty Op :=
  if v.val < 2 then .input v else
    .gate (if v.val = 3 ∨ v.val = 5 then .mul else .add) 2

def arg (v : Fin 6) (i : Fin (node v).arity) : Fin 6 :=
  if v.val = 3 then 2 else if v.val = 4 then
    (if i.val = 0 then 3 else 2) else (if i.val = 0 then 0 else 1)

/-- The sequential numbering is one possible termination witness. -/
def serial : OperandDAG (Fin 6) (Fin 6) Empty Op where
  rankBound := 6
  rank := id
  node := node
  operand := arg
  operand_lt := by decide
  outputCount := 2
  output j := if j.val = 0 then 4 else 2

def depth (v : Fin 6) : Fin 4 :=
  match v.val with
  | 0 | 1 => 0
  | 2 | 5 => 1
  | 3 => 2
  | _ => 3

/-- Layer one contains both u and d, so this is no total schedule. -/
def layered := serial.withRanking {
  bound := 4
  layer := depth
  increasing := by
    rintro u v ⟨i,rfl⟩
    exact (show ∀ w, ∀ j : Fin (node w).arity, depth (arg w j) < depth w by decide) v i
}

theorem distinct : serial ≠ layered := by
  intro h
  have := congrArg OperandDAG.rankBound h
  exact (by decide : (6 : Nat) ≠ 4) this

theorem samePorts : serial.ports = layered.ports := rfl

/-- The two edges into the squaring gate and the two ordered roots. -/
theorem interface :
    serial.operand 3 (0 : Fin 2) = 2 ∧ serial.operand 3 (1 : Fin 2) = 2 ∧
    serial.output (0 : Fin 2) = 4 ∧ serial.output (1 : Fin 2) = 2 := by decide

def copies (v : Fin 6) : Nat :=
  if v.val < 3 then 4 else if v.val = 5 then 0 else 1

private theorem count {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    Nat.card {i // p i} = (Finset.univ.filter p).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Both rankings give the vector (4,4,4,1,1,0) of output-rooted paths. -/
theorem paths (v : Fin 6) :
    serial.multiplicity v = copies v ∧ layered.multiplicity v = copies v := by
  rw [← multiplicity_ports samePorts, and_self]
  apply serial.multiplicity_unique
  unfold OutputAt PortAt Port
  simp only [count]
  decide

private theorem stored : serial.storedGateCount = 4 := by
  unfold storedGateCount Gate
  rw [count]
  decide

private theorem reachable : serial.reachableGateCount = 3 := by
  have h : serial.Reachable = fun v => copies v ≠ 0 := by
    funext v
    rw [← (paths v).1, Ne, multiplicity_eq_zero_iff, not_not]
  rw [reachableGateCount, h, count]
  decide

private theorem unfolded : serial.unfoldedGateCount = 6 := by
  rw [unfoldedGateCount_eq]
  let s := Finset.univ.filter fun v => serial.gateMask v = true
  have hs : ∀ v, v ∈ s ↔ (serial.node v).isGate = true := by
    intro v
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ v))
  let gates : Fintype serial.Gate := inferInstance
  refine (Finset.sum_subtype (F := gates) s hs serial.multiplicity).symm.trans ?_
  simp only [fun v => (paths v).1]
  decide

/-- Stored gates, reachable gates and unfolded gate occurrences for both witnesses. -/
theorem counts :
    (serial.storedGateCount = 4 ∧ serial.reachableGateCount = 3 ∧ serial.unfoldedGateCount = 6) ∧
    (layered.storedGateCount = 4 ∧ layered.reachableGateCount = 3 ∧
      layered.unfoldedGateCount = 6) := by
  obtain ⟨a,b,c⟩ := counts_ports samePorts rfl
  rw [← a, ← b, ← c, and_self]
  exact ⟨stored, reachable, unfolded⟩

open Instrumentation

/-- A once-per-vertex order, including both inputs and the unused gate. -/
def legal (order : List (Fin 6)) : Bool :=
  order.Nodup && (List.finRange 6).all fun v =>
    order.contains v && (List.ofFn (arg v)).all fun u => order.idxOf u < order.idxOf v

/-- Allocate before releasing. Keep outputs and every value needed by the suffix.
Repeated uses test membership only, so a value occupies just one slot. -/
def events (live : List (Fin 6)) : List (Fin 6) → List Allocation
  | [] => []
  | v :: rest =>
    let keep := (v :: live).filter fun u =>
      (List.ofFn serial.output).contains u ||
      rest.any fun w => (List.ofFn (arg w)).contains u
    .alloc 1 :: .release (live.length + 1 - keep.length) :: events keep rest

def observe (order : List (Fin 6)) :=
  (events [] order).foldl LiveUsage.tick LiveUsage.observer.initial

/-- Same incidence and final output retention, different peaks according to
when d is evaluated. These are two witnesses, with no minimization claim. -/
theorem schedules :
    legal [0,1,5,2,3,4] = true ∧ legal [0,1,2,3,4,5] = true ∧
    observe [0,1,5,2,3,4] = some ⟨2,3⟩ ∧ observe [0,1,2,3,4,5] = some ⟨2,5⟩ := by
  decide

end Incidence.OperandDAG.Six
