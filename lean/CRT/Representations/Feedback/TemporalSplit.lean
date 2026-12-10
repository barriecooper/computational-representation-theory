module

public import CRT.Representations.Feedback.SliceTrajectory

@[expose] public section

namespace Incidence.TimeExpansion

variable {S : Signature} (B : Slice S)

def Slice.suffixVertex (m : Nat) {n : Nat} (s : S.VSort) :
    (B.expand n).Vertex s → (B.expand (m + n)).Vertex s
  | .inl (k, w) => .inl (k.natAdd m, w)
  | .inr (k, w) => .inr (k.natAdd m, w)

theorem Slice.suffixVertex_atTime (m : Nat) {n : Nat} (k : Fin n)
    (s : S.VSort) (v : B.openPresentation.Vertex s) :
    B.suffixVertex m s (B.atTime k v) = B.atTime (k.natAdd m) v := by
  rcases v with w | ⟨side, w⟩
  · rfl
  · cases side <;> rfl

/-- Inclusion of the last n ticks and the banks at times m through m+n. -/
def Slice.suffix (m n : Nat) : Hom (B.expand n).toDiagram (B.expand (m + n)).toDiagram where
  vertex := B.suffixVertex m
  occurrence _ e := (e.1.natAdd m, e.2)
  port r i e := B.suffixVertex_atTime m e.1 (S.sort r i) (B.port r i e.2)

theorem Slice.suffix_include (m : Nat) {n : Nat} (k : Fin n) :
    (B.suffix m n).comp (B.include k) = B.include (k.natAdd m) :=
  Hom.ext_components (funext fun s => funext fun v => B.suffixVertex_atTime m k s v) rfl

variable {M : Model S}

theorem Slice.suffix_frame {m n : Nat} (p : Assignment (B.expand (m + n)) M) (k : Fin n) :
    (B.toSchedule (p.restrict (B.suffix m n))).frame k =
      (B.toSchedule p).frame (k.natAdd m) := by
  change (p.restrict (B.suffix m n)).restrict (B.include k) = p.restrict (B.include (k.natAdd m))
  rw [← Assignment.restrict_comp, B.suffix_include]

theorem Slice.suffix_state {m n : Nat} (p : Assignment (B.expand (m + n)) M)
    (s : S.VSort) (k : Fin (n + 1)) (w : B.StateWire s) :
    (B.toSchedule (p.restrict (B.suffix m n))).state s k w =
      (B.toSchedule p).state s (k.natAdd m) w := rfl

abbrev Slice.atBank {n : Nat} (p : Assignment (B.expand n) M) (k : Fin (n + 1)) :
    B.Bank M := fun s w => p.vertex s (.inr (k, w))

abbrev Slice.SplitAssignments (m n : Nat) :=
  {p : Assignment (B.expand m) M × Assignment (B.expand n) M //
    B.atBank p.1 (Fin.last m) = B.atBank p.2 0}

namespace Slice

variable {B}

def split {m n : Nat} (p : Assignment (B.expand (m + n)) M) :
    B.SplitAssignments (M := M) m n :=
  ⟨(p.restrict (B.prefix (Nat.le_add_right m n)), p.restrict (B.suffix m n)), by
    funext s w
    rfl⟩

/-- Glue bank values with the common bank read from the suffix. -/
def glueBank {m n : Nat} (p : B.SplitAssignments (M := M) m n)
    (s : S.VSort) (k : Fin ((m + n) + 1)) (w : B.StateWire s) : M.Vertex s :=
  if h : k.val < m then B.atBank p.val.1 ⟨k.val, by omega⟩ s w
  else B.atBank p.val.2 ⟨k.val - m, by omega⟩ s w

theorem glueBank_prefix {m n : Nat} (p : B.SplitAssignments (M := M) m n)
    (s : S.VSort) (k : Fin (m + 1)) (w : B.StateWire s) :
    glueBank p s (k.castLE (Nat.succ_le_succ (Nat.le_add_right m n))) w =
      B.atBank p.val.1 k s w := by
  unfold glueBank
  split
  · rfl
  · rename_i h
    have hk : k = Fin.last m := by apply Fin.ext; dsimp at h ⊢; omega
    subst k
    have hz : (⟨m - m, by omega⟩ : Fin (n + 1)) = 0 := by apply Fin.ext; simp
    change B.atBank p.val.2 ⟨m - m, _⟩ s w = _
    rw [hz]
    exact congrArg (fun b : B.Bank M => b s w) p.property.symm

theorem glueBank_suffix {m n : Nat} (p : B.SplitAssignments (M := M) m n)
    (s : S.VSort) (k : Fin (n + 1)) (w : B.StateWire s) :
    glueBank p s (k.natAdd m) w = B.atBank p.val.2 k s w := by
  unfold glueBank
  split
  · rename_i h
    simp [Fin.natAdd] at h
  · congr 2
    simp [Fin.natAdd]

def glueSchedule {m n : Nat} (p : B.SplitAssignments (M := M) m n) :
    B.Schedule (m + n) M where
  state := glueBank p
  frame := Fin.addCases
    (fun k => p.val.1.restrict (B.include k))
    (fun k => p.val.2.restrict (B.include k))
  previous := by
    intro k s w
    cases k using Fin.addCases with
    | left k =>
      rw [Fin.addCases_left]
      exact (glueBank_prefix p s k.castSucc w).symm
    | right k =>
      rw [Fin.addCases_right]
      exact (glueBank_suffix p s k.castSucc w).symm
  next := by
    intro k s w
    cases k using Fin.addCases with
    | left k =>
      rw [Fin.addCases_left]
      exact (glueBank_prefix p s k.succ w).symm
    | right k =>
      rw [Fin.addCases_right]
      exact (glueBank_suffix p s k.succ w).symm

def glue {m n : Nat} (p : B.SplitAssignments (M := M) m n) :
    Assignment (B.expand (m + n)) M := B.fromSchedule (glueSchedule p)

theorem glue_prefix {m n : Nat} (p : B.SplitAssignments (M := M) m n) :
    (glue p).restrict (B.prefix (Nat.le_add_right m n)) = p.val.1 := by
  apply Hom.ext_components
  · funext s v
    rcases v with ⟨k, w⟩ | ⟨k, w⟩
    · change ((glueSchedule p).frame (k.castAdd n)).vertex s (.inl w) = _
      simp only [glueSchedule, Fin.addCases_left]
      rfl
    · exact glueBank_prefix p s k w
  · funext r e
    obtain ⟨k, e⟩ := e
    change ((glueSchedule p).frame (k.castAdd n)).occurrence r e = _
    simp only [glueSchedule, Fin.addCases_left]
    rfl

theorem glue_suffix {m n : Nat} (p : B.SplitAssignments (M := M) m n) :
    (glue p).restrict (B.suffix m n) = p.val.2 := by
  apply Hom.ext_components
  · funext s v
    rcases v with ⟨k, w⟩ | ⟨k, w⟩
    · change ((glueSchedule p).frame (k.natAdd m)).vertex s (.inl w) = _
      simp only [glueSchedule, Fin.addCases_right]
      rfl
    · exact glueBank_suffix p s k w
  · funext r e
    obtain ⟨k, e⟩ := e
    change ((glueSchedule p).frame (k.natAdd m)).occurrence r e = _
    simp only [glueSchedule, Fin.addCases_right]
    rfl

theorem glue_split {m n : Nat} (p : Assignment (B.expand (m + n)) M) :
    glue (split p) = p := by
  apply (B.assignmentEquiv (m + n) M).injective
  apply Schedule.ext B
  · funext s k w
    change glueBank (split p) s k w = B.atBank p k s w
    unfold glueBank
    split
    · rfl
    · rename_i h
      change B.atBank p ((⟨k.val - m, by omega⟩ : Fin (n + 1)).natAdd m) s w = _
      congr 2
      apply Fin.ext
      change m + (k.val - m) = k.val
      omega
  · funext k
    change (B.toSchedule (B.fromSchedule (glueSchedule (split p)))).frame k =
      (B.toSchedule p).frame k
    have he := (B.assignmentEquiv (m + n) M).apply_symm_apply (glueSchedule (split p))
    change B.toSchedule (B.fromSchedule (glueSchedule (split p))) = _ at he
    rw [he]
    cases k using Fin.addCases with
    | left k =>
      simp only [glueSchedule, Fin.addCases_left]
      exact B.prefix_frame (Nat.le_add_right m n) p k
    | right k =>
      simp only [glueSchedule, Fin.addCases_right]
      exact B.suffix_frame p k

/-- Restriction to the two actual inclusions is the canonical assignment
bijection, with matching across exactly the common bank. -/
def splitEquiv (m n : Nat) :
    Assignment (B.expand (m + n)) M ≃ B.SplitAssignments (M := M) m n where
  toFun := split
  invFun := glue
  left_inv := glue_split
  right_inv p := Subtype.ext (Prod.ext (glue_prefix p) (glue_suffix p))

/-- Any per-tick readout, in particular the designated input or output,
respects the actual syntax split in chronological order. -/
theorem split_readouts {m n : Nat} {Y : Type*} (read : Assignment B.openPresentation M → Y)
    (p : Assignment (B.expand (m + n)) M) :
    List.ofFn (fun k => read (p.restrict (B.include k))) =
      List.ofFn (fun k => read ((split p).val.1.restrict (B.include k))) ++
      List.ofFn (fun k => read ((split p).val.2.restrict (B.include k))) := by
  rw [List.ofFn_add]
  congr 1
  · exact congrArg List.ofFn (funext fun k =>
      congrArg read (B.prefix_frame (Nat.le_add_right m n) p k).symm)
  · exact congrArg List.ofFn (funext fun k => congrArg read (B.suffix_frame p k).symm)

/-- The syntax split and the delayed trajectory split induce the same
ordered output split when the whole readouts agree. -/
theorem split_trajectory_outputs {I O : Type*} (read : B.Readouts M I O)
    (xs ys : List I) {initial final : B.Bank M}
    (p : Assignment (B.expand (xs.length + ys.length)) M)
    (t : Delayed.Trajectory read.Witness (xs ++ ys) initial final)
    (agrees : t.outputs = List.ofFn (fun k => read.output (p.restrict (B.include k)))) :
    let halves := (Delayed.Trajectory.splitEquiv xs ys initial final) t
    halves.2.1.outputs = List.ofFn (fun k => read.output ((split p).val.1.restrict (B.include k))) ∧
      halves.2.2.outputs = List.ofFn (fun k => read.output ((split p).val.2.restrict (B.include k))) := by
  let halves := Delayed.Trajectory.split xs t
  change halves.2.1.outputs = _ ∧ halves.2.2.outputs = _
  have h := Delayed.Trajectory.outputs_append halves.2.1 halves.2.2
  have he : Delayed.Trajectory.append halves.2.1 halves.2.2 = t :=
    Delayed.Trajectory.append_split xs t
  rw [he, agrees, split_readouts] at h
  exact List.append_inj h.symm (by simp)

/-- Each local vertex and occurrence is charged in exactly one piece.
The common bank is charged in both pieces and once in the total. -/
theorem split_cost (weights : Weights S) (m n : Nat) :
    storedCost weights (B.expand (m + n)) + storedCost weights (B.expand 0) =
      storedCost weights (B.expand m) + storedCost weights (B.expand n) := by
  unfold storedCost
  simp only [B.vertex_count, B.occurrence_count]
  simp only [Nat.add_mul, Nat.mul_add, Finset.sum_add_distrib, Nat.zero_mul, Nat.mul_zero,
    Finset.sum_const_zero, Nat.zero_add]
  ac_rfl

end Slice

end Incidence.TimeExpansion
