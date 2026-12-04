import PostEncoding

namespace NativePost

open Incidence.BoundedTM0 Incidence.BooleanCircuit Std.Sat

def decodeBound (q w : Nat) : Nat :=
  3 * (2 * w + 1) + 3 * (q + 1) + ((q + 1) + 10) * (3 * (q + 1) + 1)

def stepBound (q w : Nat) : Nat :=
  decodeBound q w + ((q + 1 + w) + w * 3) * 9

def vertexBound (q n f : Nat) : Nat :=
  let w := width n f
  n + 1 + ((q + 1 + w) + w * 3) + f * stepBound q w + decodeBound q w

private theorem scan_rows_le (a : Symbol) : (scanExpr (q := q) (w := w) a).rows ≤ 2 * w + 1 := by
  have h := Expr.any_rows_le
    ((List.finRange w).map fun i => (Expr.and (.ref (headBit (q := q) i)) (.ref (symbolBit i a)))) 1 ?_
  · simpa [scanExpr, Nat.mul_comm] using h
  · intro e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    simp [Expr.rows]

private theorem signal_rows_le (table : Table q 2) (sig : Signal q) :
    (signalExpr table sig).rows ≤ 3 * (q + 1) + 1 := by
  unfold signalExpr
  let sites := (List.finRange ((q + 1) * 3)).map (finProdFinEquiv.symm)
  let pick := fun p : Situation q =>
    if signalValue p.1 (lookup table p.1 p.2) sig then some (Expr.ref p) else none
  change (Expr.any (sites.filterMap pick)).rows ≤ _
  have h := Expr.any_rows_le (sites.filterMap pick) 0 (by
    intro e he
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp he
    unfold pick at hp
    split at hp
    · cases hp
      exact Nat.le_refl 0
    · contradiction)
  have hs : (sites.filterMap pick).length ≤ (q + 1) * 3 :=
    (List.length_filterMap_le (f := pick) (l := sites)).trans_eq (by simp [sites])
  simp only [Nat.zero_add, Nat.mul_one] at h
  omega

theorem decode_size (N : Net m) (cells : Cell q w → Fin N.rows.size) (table : Table q 2) :
    (decode N cells table).net.rows.size ≤ N.rows.size + decodeBound q w := by
  let S := N.batch cells 3 scanExpr
  let T := S.net.batch (Sum.elim (fun v => S.keep (cells v)) S.output)
    ((q + 1) * 3) (selectorExpr ∘ finProdFinEquiv.symm)
  change (T.net.batch (T.output ∘ finProdFinEquiv)
    (((q + 1) + (3 + 3)) + 4) (signalExpr table ∘ (signalIndex q).symm)).net.rows.size ≤
      N.rows.size + decodeBound q w
  have hs := Net.batch_size_le N cells 3 scanExpr (2 * w + 1) scan_rows_le
  have ht := Net.batch_size_le S.net (Sum.elim (fun v => S.keep (cells v)) S.output)
    ((q + 1) * 3) (selectorExpr ∘ finProdFinEquiv.symm) 1 (fun _ => Nat.le_refl 1)
  have hu := Net.batch_size_le T.net (T.output ∘ finProdFinEquiv)
    (((q + 1) + (3 + 3)) + 4) (signalExpr table ∘ (signalIndex q).symm)
    (3 * (q + 1) + 1) (fun j => signal_rows_le table ((signalIndex q).symm j))
  change S.net.rows.size ≤ _ at hs
  change T.net.rows.size ≤ _ at ht
  refine hu.trans ?_
  change T.net.rows.size + (q + 1 + 10) * (3 * (q + 1) + 1) ≤ N.rows.size + decodeBound q w
  simp only [decodeBound]
  omega

private theorem neighbor_rows_le (lo i : Int) :
    (neighbor (q := q) (w := w) lo i).rows ≤ 1 := by
  unfold neighbor
  split <;> simp [Expr.rows]

private theorem update_rows_le (lo : Int) (c : Cell q w) : (updateExpr lo c).rows ≤ 9 := by
  rcases c with (p | i) | ⟨i, a⟩
  · simp [updateExpr, Expr.rows]
  · have h₁ := neighbor_rows_le (q := q) (w := w) lo (coord lo i + 1)
    have h₂ := neighbor_rows_le (q := q) (w := w) lo (coord lo i - 1)
    simp only [headBit, updateExpr, Expr.rows, Nat.zero_add, Nat.add_zero]
    omega
  · simp [updateExpr, Expr.rows]

theorem step_size (N : Net m) (cells : Cell q w → Fin N.rows.size) (table : Table q 2) (lo : Int) :
    (step N cells table lo).net.rows.size ≤ N.rows.size + stepBound q w := by
  let D := decode N cells table
  have hd := decode_size N cells table
  have hu := Net.batch_size_le D.net
    (Sum.elim (fun c => D.keep (cells c)) (D.output ∘ signalIndex q))
    ((q + 1 + w) + w * 3) (updateExpr lo ∘ (cellIndex q w).symm) 9
    (fun j => update_rows_le lo ((cellIndex q w).symm j))
  change (D.net.batch _ _ _).net.rows.size ≤ _ at hu
  change (D.net.batch _ _ _).net.rows.size ≤ _
  exact hu.trans (by simpa [stepBound, Nat.add_assoc] using
    Nat.add_le_add_right hd (((q + 1 + w) + w * 3) * 9))

private theorem init_rows_le (lo : Int) (n : Nat) (c : Cell q w) :
    (initExpr lo n c).rows ≤ 1 := by
  rcases c with (p | i) | ⟨i, a⟩
  · simp [initExpr, Expr.rows]
  · simp [initExpr, Expr.rows]
  · simp only [initExpr]
    split
    · simp [Expr.rows]
    · split
      · simp [Expr.rows]
      · split <;> simp [Expr.rows]

theorem init_size (n f q : Nat) :
    (initFrame n f q).net.rows.size ≤ n + 1 + ((q + 1 + width n f) + width n f * 3) := by
  have h := Net.batch_size_le (inputNet n) inputWire ((q + 1 + width n f) + width n f * 3)
    (initExpr (lower f) n ∘ (cellIndex q (width n f)).symm) 1
    (fun j => init_rows_le _ _ ((cellIndex q (width n f)).symm j))
  simpa only [initFrame, initBlock, inputNet, Array.size_ofFn, Nat.mul_one] using h

theorem unroll_size (m : Table q 2) (lo : Int) (r : Nat) (F : Frame n q w) :
    (unroll m lo r F).net.rows.size ≤ F.net.rows.size + r * stepBound q w := by
  induction r generalizing F with
  | zero => simp [unroll]
  | succ r ih =>
    have ht := ih (F.advance m lo)
    have hs : (F.advance m lo).net.rows.size ≤ F.net.rows.size + stepBound q w :=
      step_size F.net F.cells m lo
    simp only [unroll, Nat.succ_mul]
    omega

theorem vertex_bound (m : Table q 2) (n f : Nat) :
    (final m n f).net.rows.size ≤ vertexBound q n f := by
  have hi := init_size n f q
  have hr := unroll_size m (lower f) f (initFrame n f q)
  have hd := decode_size (reached m n f).net (reached m n f).cells m
  change (reached m n f).net.rows.size ≤ _ at hr
  change (final m n f).net.rows.size ≤ _ at hd
  dsimp only [vertexBound]
  omega

theorem fixed_counts (C : Circuit n v) (x : Fin n → Bool) :
    (fixed C x).clauses.size ≤ 4 * v + 1 ∧
    ((fixed C x).clauses.toList.map CNF.Clause.size).sum ≤ 8 * v + 1 := by
  have units (rows : List (Fin v)) :
      let us := rows.filterMap (fun j => match C.row j with
        | .input i => some (unitClause j (x i))
        | _ => none)
      us.length ≤ rows.length ∧ (us.map CNF.Clause.size).sum ≤ rows.length := by
    induction rows with
    | nil => simp
    | cons j rows ih =>
      dsimp only at ih
      cases h : C.row j <;>
        simp [h, unitClause] at ih ⊢ <;> omega
  obtain ⟨hc, hl⟩ := C.emitted_bounds
  obtain ⟨hu, hv⟩ := units (List.finRange v)
  change (inputUnits C x).length ≤ _ at hu
  change ((inputUnits C x).map CNF.Clause.size).sum ≤ _ at hv
  simp only [List.length_finRange] at hu hv
  change ((C.emitted.toArray ++ (inputUnits C x).toArray).size ≤ _) ∧
    (((C.emitted.toArray ++ (inputUnits C x).toArray).toList.map CNF.Clause.size).sum ≤ _)
  simp only [Array.size_append, List.size_toArray, Array.toList_append, List.map_append,
    List.sum_append]
  constructor <;> omega

theorem bit_bound (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    let u := vertexBound q n f
    (generateBits m n f x).length ≤
      (2 * (u + 1) + 1) + 2 * (4 * u + 2) + (8 * u + 1) * (u + 2) := by
  let v := (final m n f).net.rows.size
  let u := vertexBound q n f
  have hv : v ≤ u := vertex_bound m n f
  have hh : (v + 1).log2 ≤ u + 1 := (Nat.log2_le_self _).trans (by omega)
  have hw : 1 + Bits.indexWidth v ≤ u + 2 := by
    have hl := Nat.log2_le_self v
    unfold Bits.indexWidth
    split <;> omega
  let formula := generate m n f x
  have hc : formula.clauses.size ≤ 4 * v + 1 := (fixed_counts (acceptanceCircuit m n f) x).1
  have hl : (formula.clauses.toList.map CNF.Clause.size).sum ≤ 8 * v + 1 :=
    (fixed_counts (acceptanceCircuit m n f) x).2
  have hmul := Nat.mul_le_mul (hl.trans (by omega : 8 * v + 1 ≤ 8 * u + 1)) hw
  change (Bits.write formula).length ≤
    (2 * (u + 1) + 1) + 2 * (4 * u + 2) + (8 * u + 1) * (u + 2)
  rw [Bits.write_length]
  change (2 * (v + 1).log2 + 1) + 2 * (formula.clauses.size + 1) +
    (formula.clauses.toList.map CNF.Clause.size).sum * (1 + Bits.indexWidth v) ≤ _
  omega

#print axioms vertex_bound
#print axioms fixed_counts
#print axioms bit_bound

end NativePost
