module

public import Incidence.NativePost.PostJoin

@[expose] public section

namespace NativePost.Net

open Incidence.BooleanCircuit

/-- Additive stored-row weight. This does not unfold shared operands. -/
def storedWeight (N : Net m) (w : Node (Fin m) Nat → Nat) : Nat :=
  (N.rows.toList.map w).sum

theorem prefix_take {B R : Net m} (h : B.Prefix R) :
    R.rows.toList.take B.rows.size = B.rows.toList := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h.size_le]
  · intro i hi hj
    simpa using h.row_eq i (by simpa using hj)

theorem joinRows_toList (B L R : Net m) (hr : B.Prefix R) :
    (joinRows B L R hr).toList =
      L.rows.toList ++ ((R.rows.toList.drop B.rows.size).map
        (Node.map (joinIndex B.rows.size L.rows.size))) := by
  simp only [joinRows, Array.toList_append, Array.toList_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_drop, Array.getElem_toList]

/-- Copying the base in each branch counts its row weights twice. The join counts them once. -/
theorem join_storedWeight (B L R : Net m) (hl : B.Prefix L) (hr : B.Prefix R)
    (w : Node (Fin m) Nat → Nat)
    (rename : ∀ row f, w (row.map f) = w row) :
    (join B L R hl hr).storedWeight w + B.storedWeight w =
      L.storedWeight w + R.storedWeight w := by
  have dropWeight : (((R.rows.toList.drop B.rows.size).map
        (Node.map (joinIndex B.rows.size L.rows.size))).map w) =
      (R.rows.toList.drop B.rows.size).map w := by
    rw [List.map_map]
    congr 1
    funext row
    exact rename row _
  have splitWeight := congrArg (fun rows => (rows.map w).sum)
    (List.take_append_drop B.rows.size R.rows.toList)
  rw [prefix_take hr, List.map_append, List.sum_append] at splitWeight
  simp only [storedWeight, join, joinRows_toList, List.map_append, List.sum_append, dropWeight]
  omega

def gateWeight (r : Node I V) : Nat := if r.isGate then 1 else 0

theorem join_gates (B L R : Net m) (hl : B.Prefix L) (hr : B.Prefix R) :
    (join B L R hl hr).storedWeight gateWeight + B.storedWeight gateWeight =
      L.storedWeight gateWeight + R.storedWeight gateWeight :=
  join_storedWeight B L R hl hr _ (fun row f => by cases row <;> rfl)

theorem join_operands (B L R : Net m) (hl : B.Prefix L) (hr : B.Prefix R) :
    (join B L R hl hr).storedWeight (fun row => row.operands.length) +
        B.storedWeight (fun row => row.operands.length) =
      L.storedWeight (fun row => row.operands.length) +
        R.storedWeight (fun row => row.operands.length) :=
  join_storedWeight B L R hl hr _ (fun row f => by rw [map_operands, List.length_map])

/-- Each suffix row has at most two remapped operand fields. -/
theorem suffix_remap_bound (B L R : Net m) :
    (((R.rows.toList.drop B.rows.size).map fun row => (row.map
      (joinIndex B.rows.size L.rows.size)).operands.length).sum) ≤
        2 * (R.rows.size - B.rows.size) := by
  have bound (rows : List (Node (Fin m) Nat)) :
      (rows.map fun row => (row.map (joinIndex B.rows.size L.rows.size)).operands.length).sum
        ≤ 2 * rows.length := by
    induction rows with
    | nil => simp
    | cons row rows ih =>
      have h : (row.map (joinIndex B.rows.size L.rows.size)).operands.length ≤ 2 := by
        cases row <;> simp [Node.map, Node.operands]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  simpa using bound (R.rows.toList.drop B.rows.size)

#print axioms join_storedWeight
#print axioms suffix_remap_bound

end NativePost.Net
