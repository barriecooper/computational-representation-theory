module

public import CRT.Transformations.PartitionSchedule
public import CRT.Transformations.Reciprocal.Endpoints
import Mathlib.Tactic.Ring

@[expose] public section

namespace Incidence.ReciprocalPartition

open ReciprocalSchedule
open PresentationContraction (ChargedOperation)
open scoped BigOperators

variable {R : Type*} [CommRing R]

inductive PairRegister
  | clock | u | v | fstRow | sndRow | pivot | ju | jv
  deriving DecidableEq

open PairRegister

/-- Straight-line evaluation of the two pair residuals, their determinant,
and the two off-diagonal Jacobian entries. Each register is an explicit
operand and the temporary values are overwritten only after their last use. -/
def pairProgram : List (Instruction PairRegister R) :=
  [ .mul fstRow (.register v) (.register v)
  , .sub sndRow (.register u) (.register clock)
  , .sub fstRow (.register sndRow) (.register fstRow)
  , .mul sndRow (.register u) (.register u)
  , .sub sndRow (.register v) (.register sndRow)
  , .mul pivot (.constant 4) (.register u)
  , .mul pivot (.register pivot) (.register v)
  , .sub pivot (.constant 1) (.register pivot)
  , .mul ju (.constant (-2)) (.register u)
  , .mul jv (.constant (-2)) (.register v) ]

def pairInput (x a b : R) : PairRegister → R
  | .clock => x
  | .u => a
  | .v => b
  | _ => 0

def pairOutput (x a b : R) : PairRegister → R
  | .clock => x
  | .u => a
  | .v => b
  | .fstRow => (pairRows x a b).1
  | .sndRow => (pairRows x a b).2
  | .pivot => determinant a b
  | .ju => -2 * a
  | .jv => -2 * b

theorem pairProgram_correct (x a b : R) :
    run (fun _ => none) (pairInput x a b) pairProgram = some (pairOutput x a b) := by
  simp only [pairProgram, run, Instruction.run, Operand.read, Option.bind]
  congr 1
  funext k
  cases k <;> simp [pairInput, pairOutput, pairRows, determinant, pow_two, Function.update]

theorem pairProgram_cost : cost (pairProgram (R := R)) = (4, 6, 0) := by
  unfold pairProgram cost
  simp only [List.map_cons, List.map_nil, Instruction.charge]
  decide

variable {I G : Type*} [DecidableEq I] [DecidableEq G] {p : Partition I G}

/-- Run the local kernel once for each pair in the supplied partition order. -/
def Orders.runPairPrograms (o : Orders p) (x : R) (u v : I → R) :
    List (List (Option (PairRegister → R))) :=
  o.groups.map fun j => (o.members j).map fun i => run (fun _ => none)
    (pairInput x (u i) (v i)) pairProgram

theorem Orders.runPairPrograms_correct (o : Orders p) (x : R) (u v : I → R) :
    o.runPairPrograms x u v =
      o.groups.map fun j => (o.members j).map fun i => some (pairOutput x (u i) (v i)) := by
  simp [Orders.runPairPrograms, pairProgram_correct]

theorem Orders.pairProgram_totals (o : Orders p) :
    let calls := (o.groups.map fun j => (o.members j).length).sum
    let c := cost (pairProgram (R := R))
    (calls * c.1, calls * c.2.1, calls * c.2.2) = (4 * p.pairs.card, 6 * p.pairs.card, 0) := by
  simp [o.totalLength, pairProgram_cost, Nat.mul_comm]

/-- Apply a prepared sparse graph derivative. Both coefficients for a
pair are supplied wires. A running sum starts at a free zero register. -/
def applyGraphGroup (indices : List I) (weights : I → R × R) (w : Fin 2 × I → R) :
    R × (ℕ × ℕ) :=
  indices.foldr (fun i (value, additions, multiplications) =>
    ((weights i).1 * w (0, i) + (weights i).2 * w (1, i) + value,
      additions + 2, multiplications + 2)) (0, 0, 0)

omit [DecidableEq I] in
theorem applyGraphGroup_spec (indices : List I) (weights : I → R × R) (w : Fin 2 × I → R) :
    applyGraphGroup indices weights w =
      ((indices.map fun i => (weights i).1 * w (0, i) + (weights i).2 * w (1, i)).sum,
        2 * indices.length, 2 * indices.length) := by
  induction indices with
  | nil => rfl
  | cons i js ih =>
    change (let (value, additions, multiplications) := applyGraphGroup js weights w
      ((weights i).1 * w (0, i) + (weights i).2 * w (1, i) + value,
        additions + 2, multiplications + 2)) = _
    rw [ih]
    simp [Nat.mul_succ]

/-- Both weight vectors are extracted by selection from the prepared
derivative matrix. Only pairs in the supplied order are executed. -/
def Orders.applyGraph (o : Orders p) (weights : Matrix G (Fin 2 × I) R)
    (w : Fin 2 × I → R) : List (R × (ℕ × ℕ)) :=
  o.groups.map fun j => applyGraphGroup (o.members j) (fun i => (weights j (0, i), weights j (1, i))) w

open Matrix in
theorem Orders.applyGraph_correct [Fintype I] (o : Orders p) (u v : I → R) (s : G → R)
    (w : Fin 2 × I → R) :
    (o.applyGraph (graphGradient p.members u v s) w).map Prod.fst =
      o.groups.map (fun j => (graphGradient p.members u v s *ᵥ w) j) := by
  rw [Orders.applyGraph, List.map_map]
  apply List.map_congr_left
  intro j _
  change (applyGraphGroup (o.members j) (fun i => _) w).1 = _
  rw [applyGraphGroup_spec]
  change (List.map _ _).sum = _
  have hmem := List.sum_toFinset
    (fun i => graphGradient p.members u v s j (0, i) * w (0, i) +
      graphGradient p.members u v s j (1, i) * w (1, i)) (o.members_nodup j)
  rw [← hmem, o.members_set, graphGradient_apply_velocity, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [graphGradient, hi, pairGradient, determinantDifferential]
  ring

theorem Orders.applyGraph_cost (o : Orders p) (weights : Matrix G (Fin 2 × I) R)
    (w : Fin 2 × I → R) :
    ((o.applyGraph weights w).map (fun result => result.2.1)).sum = 2 * p.pairs.card ∧
    ((o.applyGraph weights w).map (fun result => result.2.2)).sum = 2 * p.pairs.card := by
  simp only [Orders.applyGraph, List.map_map, Function.comp_def, applyGraphGroup_spec]
  rw [← o.totalLength]
  suffices h : (o.groups.map fun j => 2 * (o.members j).length).sum =
      2 * (o.groups.map fun j => (o.members j).length).sum from ⟨h, h⟩
  induction o.groups with
  | nil => simp
  | cons j js ih => simp [ih, Nat.mul_add]

open Matrix in
theorem diagonalHomotopy_velocity {B E : Type*} [Fintype B] [Fintype E] [DecidableEq E]
    (q : E → R) (z : B ⊕ E → R) :
    (fromBlocks (0 : Matrix B B R) 0 0 (diagonal q)) *ᵥ z =
      Sum.elim (fun _ : B => (0 : R)) (fun i => q i * z (.inr i)) := by
  rw [fromBlocks_mulVec]
  ext (i | i) <;> simp [Matrix.mulVec_diagonal, Function.comp_def]

/-- The sparse homotopy writes one zero for each old slot and one product
for each reciprocal slot. The old zero rows are emitted by selection. -/
def runHomotopyRows {E : Type*} (indices : List E) (q t : E → R) : List R × ℕ :=
  indices.foldr (fun i (out, muls) => (q i * t i :: out, muls + 1)) ([], 0)

theorem runHomotopyRows_spec {E : Type*} (indices : List E) (q t : E → R) :
    runHomotopyRows indices q t = (indices.map fun i => q i * t i, indices.length) := by
  induction indices with
  | nil => rfl
  | cons i is ih =>
    change (let (out, muls) := runHomotopyRows is q t; (q i * t i :: out, muls + 1)) = _
    rw [ih]
    rfl

/-- Apply a prepared pair Jacobian using its two off-diagonal entries. -/
def applyPairJacobian (ju jv du dv : R) : (R × R) × (ℕ × ℕ) :=
  ((du + jv * dv, dv + ju * du), (2, 2))

theorem applyPairJacobian_spec (u v du dv : R) :
    applyPairJacobian (-2 * u) (-2 * v) du dv = (pairDifferential u v du dv, (2, 2)) := by
  simp [applyPairJacobian, pairDifferential, sub_eq_add_neg]

end Incidence.ReciprocalPartition
