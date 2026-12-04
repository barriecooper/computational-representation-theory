import IndexedTableau

namespace NumberedLayout

open Turing MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Tableau
open IndexedTableau

variable {k : Nat} {State : Type} [Fintype State] (order : Numbering k State)
variable {n T t c : Nat} {l : Loc k State}

private theorem slot_lt {row rows width slot : Nat}
    (hr : row < rows) (hs : slot < width) : row * width + slot < rows * width := by
  calc
    _ < (row + 1) * width := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hs _
    _ ≤ _ := Nat.mul_le_mul_right _ hr

theorem globIndex_lt (l : GlobLoc k State) : globIndex order l < globWidth k State := by
  cases l with
  | sit j i =>
    exact (slot_lt j.isLt i.isLt).trans_le (Nat.le_add_right _ _)
  | attr a j =>
    have h := slot_lt (order.attributes a).isLt j.isLt
    simp only [globIndex, globWidth]
    omega

theorem featureIndex_lt (f : GFeat State) :
    featureIndex order f < Fintype.card (Option State) + 4 := by
  cases f with
  | state q => exact (order.states q).isLt.trans_le (Nat.le_add_right _ _)
  | out o => exact Nat.add_lt_add_left o.index_lt _

theorem globAt_globIndex (l : GlobLoc k State) : globAt order (globIndex order l) = l := by
  cases l with
  | sit j i =>
    have h := slot_lt j.isLt i.isLt
    simp only [globAt, globIndex, dite_eq_left h, Nat.mul_add_div_of_lt j.val i.isLt,
      Nat.mul_add_mod_of_lt i.isLt]
  | attr a j =>
    have ha := (order.attributes a).isLt
    have hj := j.isLt
    have hex : globIndex order (.attr a j) = numSit k State * (k + 1) +
        (order.attributes a * (numSit k State + 1) + j) := by
      simp only [globIndex, Nat.add_assoc]
    rw [hex]
    unfold globAt
    split_ifs with h₁ h₂
    · omega
    · simp only [Nat.add_sub_cancel_left, Nat.mul_add_div_of_lt _ hj, Nat.mul_add_mod_of_lt hj]
      change GlobLoc.attr (order.attributes.symm (order.attributes a)) j = .attr a j
      rw [Equiv.symm_apply_apply]
    · exfalso
      apply h₂
      simpa only [Nat.add_sub_cancel_left, Nat.mul_add_div_of_lt _ hj] using ha

theorem featureAt_featureIndex (f : GFeat State) : featureAt order (featureIndex order f) = f := by
  cases f with
  | state q =>
    change featureAt order (order.states q).val = _
    unfold featureAt
    rw [dite_eq_left (order.states q).isLt]
    exact congrArg GFeat.state (order.states.symm_apply_apply q)
  | out o =>
    simp [featureAt, featureIndex, Nat.not_lt.mpr (Nat.le_add_right _ _), OutView.ofIndex_index]

theorem globIndex_globAt {m : Nat} (hm : m < globWidth k State) :
    globIndex order (globAt order m) = m := by
  simp only [globWidth] at hm
  rw [globAt]
  split_ifs with h₁ h₂
  · exact Nat.div_add_mod' m (k + 1)
  · simp only [globIndex, Equiv.apply_symm_apply]
    have := Nat.div_add_mod' (m - numSit k State * (k + 1)) (numSit k State + 1)
    omega
  · have : m - numSit k State * (k + 1) <
        Fintype.card (Attr k State) * (numSit k State + 1) := by omega
    exact absurd ((Nat.div_lt_iff_lt_mul (by omega)).2 this) h₂

theorem featureIndex_featureAt {m : Nat} (hm : m < Fintype.card (Option State) + 4) :
    featureIndex order (featureAt order m) = m := by
  rw [featureAt]
  split_ifs with h
  · simp [featureIndex]
  · have hi : m - Fintype.card (Option State) < 4 := by omega
    simp only [featureIndex, OutView.index_ofIndex hi]
    omega

theorem gf_offset_lt (f : GFeat State) (b : Bool) (j : Fin 8) :
    offset order T 0 (.gf f b j) < colStart k State T := by
  have h₁ := gadgetIdx_lt (featureIndex order f) b j
  have h₂ := featureIndex_lt order f
  simp only [offset, colStart, gfWidth]
  omega

private theorem col_gadget_lt (f : ColFeat k) (b : Bool) (j : Fin 8) :
    gadgetIdx f.idx b j < colWidth k := by
  have h₁ := gadgetIdx_lt f.idx b j
  have h₂ := f.idx_lt
  simp only [colWidth]
  omega

theorem offset_lt (hc : c < numCols T) (l : Loc k State) :
    offset order T c l < blockSize k State T := by
  cases l with
  | scan l =>
    have := scan_offset_lt_globStart hc l
    simp only [offset, blockSize, colStart, gfStart]
    omega
  | glob l =>
    have := globIndex_lt order l
    simp only [offset, blockSize, colStart, gfStart]
    omega
  | gf f b j =>
    exact (gf_offset_lt order f b j).trans_le (Nat.le_add_right _ _)
  | col f b j =>
    simpa only [offset, blockSize, Nat.add_assoc] using
      Nat.add_lt_add_left (slot_lt hc (col_gadget_lt f b j)) (colStart k State T)

theorem position_offset (hl : l.ColOK T c) : position order T (offset order T c l) = (c, l) := by
  have hgs : globStart k T ≤ gfStart k State T := Nat.le_add_right _ _
  have hgc : gfStart k State T ≤ colStart k State T := Nat.le_add_right _ _
  rcases l with l | l | ⟨f, b, j⟩ | ⟨f, b, j⟩ <;> simp only [Loc.ColOK] at hl
  · simp only [position, offset, scan_offset_lt_globStart hl l, ↓reduceIte,
      Nat.mul_add_div_of_lt c l.idx_lt, Nat.mul_add_mod_of_lt l.idx_lt, ScanLoc.ofIdx_idx]
  · have hi := globIndex_lt order l
    subst c
    have h₁ : ¬ globStart k T + globIndex order l < globStart k T := by omega
    have h₂ : globStart k T + globIndex order l < gfStart k State T :=
      Nat.add_lt_add_left hi _
    simp only [position, offset, h₁, h₂, ↓reduceIte, Nat.add_sub_cancel_left, globAt_globIndex]
  · subst c
    have h := gf_offset_lt (T := T) order f b j
    simp only [offset] at h
    simp (disch := omega) only [position, offset, ite_eq_left, ite_eq_right,
      Nat.add_sub_cancel_left, gadgetIdx_div, featureAt_featureIndex, gadgetB_gadgetIdx,
      gadgetJ_gadgetIdx]
  · have hw := col_gadget_lt f b j
    have h₃ : colStart k State T + c * colWidth k + gadgetIdx f.idx b j - colStart k State T =
        gadgetIdx f.idx b j + c * colWidth k := by omega
    simp (disch := omega) only [position, offset, ite_eq_right, h₃, Nat.add_mul_div_of_lt c hw,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw, gadgetIdx_div, ColFeat.ofIdx_idx,
      gadgetB_gadgetIdx, gadgetJ_gadgetIdx]

theorem offset_injective {l' : Loc k State} {c' : Nat}
    (h : l.ColOK T c) (h' : l'.ColOK T c')
    (he : offset order T c l = offset order T c' l') : (c, l) = (c', l') :=
  (position_offset order h).symm.trans
    ((congrArg (position order T) he).trans (position_offset order h'))

private theorem gadget_decode (m : Nat) : gadgetIdx (m / 16) (gadgetB m) (gadgetJ m) = m := by
  simp only [gadgetIdx, gadgetB, gadgetJ]
  by_cases h : 8 ≤ m % 16 <;>
    simp only [h, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false, mul_one, mul_zero,
      add_zero] <;> omega

theorem offset_position {r : Nat} (hr : r < blockSize k State T) :
    let (c, l) := position order T r
    l.ColOK T c ∧ offset order T c l = r := by
  unfold position
  split_ifs with h₁ h₂ h₃
  · have hw := scanWidth_pos (k := k)
    simp only [Loc.ColOK, offset, ScanLoc.idx_ofIdx (Nat.mod_lt _ hw)]
    exact ⟨(Nat.div_lt_iff_lt_mul hw).2 h₁, by rw [Nat.mul_comm]; exact Nat.div_add_mod r _⟩
  · have hi : r - globStart k T < globWidth k State := by
      simp only [gfStart] at h₂
      omega
    simp only [Loc.ColOK, offset, globIndex_globAt order hi, true_and]
    omega
  · have hs : r - gfStart k State T < 16 * (Fintype.card (Option State) + 4) := by
      simp only [colStart, gfWidth] at h₃
      omega
    have hi := (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).2 (by simpa only [Nat.mul_comm] using hs)
    simp only [Loc.ColOK, offset, featureIndex_featureAt order hi, gadget_decode, true_and]
    omega
  · have hw : 0 < colWidth k := by simp [colWidth]
    have hm : r - colStart k State T < numCols T * colWidth k := by
      simp only [blockSize] at hr
      omega
    have hmod := Nat.mod_lt (r - colStart k State T) hw
    have hi := (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).2
      (show (r - colStart k State T) % colWidth k < (1 + 4 * k) * 16 from
        (Nat.mul_comm _ _).subst hmod)
    simp only [Loc.ColOK, offset, ColFeat.idx_ofIdx hi, gadget_decode]
    refine ⟨(Nat.div_lt_iff_lt_mul hw).2 hm, ?_⟩
    have := Nat.div_add_mod' (r - colStart k State T) (colWidth k)
    omega

def atWire (n T t : Nat) (l : Loc k State) (c : Nat) : Nat :=
  n + 2 + t * blockSize k State T + offset order T c l

theorem wire_bounds (ht : t ≤ T) (hl : l.ColOK T c) :
    n ≤ atWire order n T t l c ∧ atWire order n T t l c < n + numGates k State T := by
  have h := offset_lt order hl.lt l
  have ht' := Nat.mul_le_mul_right (blockSize k State T) (Nat.succ_le_succ ht)
  simp only [atWire, numGates, Nat.succ_mul] at ht' ⊢
  omega

theorem gate_at [DecidableEq State] (hl : l.ColOK T c)
    (init : Nat → Nat → Loc k State → Bool) (action : Situation k State → Action k Bool State) :
    gate order init action n T (atWire order n T t l c - n) =
      if t = 0 then (.const (init T c l), []) else
        let (op, a, b) := gateTerms order action l
        (op, argsOf op (resolve order n T t c a) (resolve order n T t c b)) := by
  have h := offset_lt order hl.lt l
  have hn : ¬ atWire order n T t l c - n < 2 := by simp only [atWire]; omega
  have hi : atWire order n T t l c - n - 2 = offset order T c l + t * blockSize k State T := by
    simp only [atWire]
    omega
  simp only [gate, hn, ↓reduceIte, hi, Nat.add_mul_div_of_lt t h, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt h, position_offset order hl]

#print axioms globAt_globIndex
#print axioms globIndex_globAt
#print axioms featureAt_featureIndex
#print axioms featureIndex_featureAt
#print axioms position_offset
#print axioms offset_position
#print axioms offset_injective
#print axioms wire_bounds
#print axioms gate_at

end NumberedLayout
