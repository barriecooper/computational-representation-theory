module

public import Incidence.NativePost.PostCNF

@[expose] public section

namespace NativePost

open Incidence.BoundedTM0 Incidence.BooleanCircuit Std.Sat

theorem inputNet_inputs (n : Nat) : (inputNet n).InputPrefix := by
  refine ⟨by simp [inputNet], ?_⟩
  intro j i
  change (Array.ofFn fun k : Fin (n + 1) =>
    if h : k.val < n then Node.input (V := Nat) (⟨k.val, h⟩ : Fin n) else .constant false)[j.val] =
      .input i ↔ _
  rw [Array.getElem_ofFn]
  by_cases h : j.val < n
  · simp [h, Fin.ext_iff]
  · have hn : j.val ≠ i.val := fun eq => h (eq ▸ i.isLt)
    simp [h, hn]

theorem decode_inputPrefix (N : Net m) (h : N.InputPrefix)
    (cells : Cell q w → Fin N.rows.size) (table : Table q 2) :
    (decode N cells table).net.InputPrefix := by
  let S := N.batch cells 3 scanExpr
  let T := S.net.batch (Sum.elim (fun v => S.keep (cells v)) S.output)
    ((q + 1) * 3) (selectorExpr ∘ finProdFinEquiv.symm)
  have hs : S.net.InputPrefix := N.batch_inputPrefix h cells 3 scanExpr
  have ht : T.net.InputPrefix := Net.batch_inputPrefix _ hs _ _ _
  exact T.net.batch_inputPrefix ht (T.output ∘ finProdFinEquiv)
    (((q + 1) + (3 + 3)) + 4) (signalExpr table ∘ (signalIndex q).symm)

theorem step_inputPrefix (N : Net m) (h : N.InputPrefix)
    (cells : Cell q w → Fin N.rows.size) (table : Table q 2) (lo : Int) :
    (step N cells table lo).net.InputPrefix := by
  let D := decode N cells table
  exact D.net.batch_inputPrefix (decode_inputPrefix N h cells table)
    (Sum.elim (fun c => D.keep (cells c)) (D.output ∘ signalIndex q))
    ((q + 1 + w) + w * 3) (updateExpr lo ∘ (cellIndex q w).symm)

theorem unroll_inputPrefix (m : Table q 2) (lo : Int) (r : Nat)
    (F : Frame n q w) (h : F.net.InputPrefix) : (unroll m lo r F).net.InputPrefix := by
  induction r generalizing F with
  | zero => exact h
  | succ r ih =>
    exact ih (F.advance m lo) (step_inputPrefix F.net h F.cells m lo)

theorem final_inputPrefix (m : Table q 2) (n f : Nat) :
    (final m n f).net.InputPrefix := by
  have hi : (initFrame n f q).net.InputPrefix :=
    (inputNet n).batch_inputPrefix (inputNet_inputs n) inputWire _
      (initExpr (lower f) n ∘ (cellIndex q (width n f)).symm)
  have hr : (reached m n f).net.InputPrefix :=
    unroll_inputPrefix m (lower f) f (initFrame n f q) hi
  exact decode_inputPrefix _ hr (reached m n f).cells m

theorem row_input_iff (m : Table q 2) (n f : Nat)
    (j : Fin (final m n f).net.rows.size) (i : Fin n) :
    (acceptanceCircuit m n f).row j = .input i ↔ j.val = i.val := by
  let N := (final m n f).net
  have raw := N.boundedRow_raw j
  have h := (final_inputPrefix m n f).input_at j i
  change N.boundedRow j = .input i ↔ _
  rw [← h, ← raw]
  cases N.boundedRow j <;> simp [Node.map]

theorem inputUnits_exact (m : Table q 2) (x : Fin n → Bool) (f : Nat) :
    inputUnits (acceptanceCircuit m n f) x =
      (List.finRange n).map fun i => unitClause
        (Fin.castLE (final_inputPrefix m n f).size_le i) (x i) := by
  let v := (final m n f).net.rows.size
  let C : Circuit n v := acceptanceCircuit m n f
  let h := (final_inputPrefix m n f).size_le
  let unit := fun i : Fin n => unitClause (Fin.castLE h i) (x i)
  let select := fun j : Fin v => match C.row j with
    | .input i => some (unitClause j (x i))
    | _ => none
  unfold inputUnits
  change (List.finRange v).filterMap select = (List.finRange n).map unit
  have heq : v = n + (v - n) := by omega
  have hn : n + (v - n) ≤ v := by omega
  have splitRows : List.finRange v =
      ((List.finRange n).map (Fin.castLE h)) ++
        ((List.finRange (v - n)).map fun i => Fin.castLE hn (Fin.natAdd n i)) := by
    apply List.ext_getElem
    · simp
      omega
    · intro i hi₁ hi₂
      by_cases hi : i < n
      · have hl : i < ((List.finRange n).map (Fin.castLE h)).length := by simpa using hi
        rw [List.getElem_append_left hl]
        simp
      · have hl : ((List.finRange n).map (Fin.castLE h)).length ≤ i := by
          simpa using (Nat.le_of_not_gt hi)
        rw [List.getElem_append_right hl]
        simp [Fin.ext_iff]
        omega
  rw [splitRows, List.filterMap_append]
  have prefixUnits : ((List.finRange n).map (Fin.castLE h)).filterMap select =
      (List.finRange n).map unit := by
    rw [List.filterMap_map]
    induction List.finRange n with
    | nil => rfl
    | cons i is ih =>
      have hr : C.row (Fin.castLE h i) = .input i :=
        (row_input_iff m n f (Fin.castLE h i) i).mpr rfl
      have hs : (select ∘ Fin.castLE h) i = some (unit i) := by
        simp [select, unit, hr]
      rw [List.filterMap_cons, hs]
      change unit i :: List.filterMap (select ∘ Fin.castLE h) is = _
      rw [ih]
      rfl
  have suffix : ((List.finRange (v - n)).map fun i => Fin.castLE hn (Fin.natAdd n i)).filterMap
      select = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro j hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
    unfold select
    split
    · next y hy =>
      have he := (row_input_iff m n f _ y).mp hy
      have hylt := y.isLt
      simp [Fin.val_natAdd] at he
      omega
    · rfl
  simp [prefixUnits, suffix, unit]

theorem inputUnits_count (m : Table q 2) (x : Fin n → Bool) (f : Nat) :
    (inputUnits (acceptanceCircuit m n f) x).length = n := by
  simp [inputUnits_exact]

theorem fixed_counts_prefix (m : Table q 2) (x : Fin n → Bool) (f : Nat) :
    let v := (final m n f).net.rows.size
    (generate m n f x).clauses.size ≤ 3 * v + 1 + n ∧
      ((generate m n f x).clauses.toList.map CNF.Clause.size).sum ≤ 7 * v + 1 + n := by
  let C := acceptanceCircuit m n f
  have hl : ((inputUnits C x).map CNF.Clause.size).sum = n := by
    change ((inputUnits (acceptanceCircuit m n f) x).map CNF.Clause.size).sum = n
    rw [inputUnits_exact]
    simp [List.map_map, Function.comp_def, unitClause]
  have hc : (inputUnits C x).length = n := inputUnits_count m x f
  obtain ⟨baseC, baseL⟩ := C.emitted_bounds
  change (fixed C x).clauses.size ≤ _ ∧ ((fixed C x).clauses.toList.map CNF.Clause.size).sum ≤ _
  rw [fixed_clauses]
  simp only [Array.size_append, List.size_toArray, hc, Array.toList_append,
    List.map_append, List.sum_append, hl]
  exact ⟨Nat.add_le_add_right baseC n, Nat.add_le_add_right baseL n⟩

#print axioms row_input_iff
#print axioms inputUnits_exact
#print axioms inputUnits_count
#print axioms fixed_counts_prefix

end NativePost
