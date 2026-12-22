module

public import CRT.Representations.Feedback.SliceTrajectory

/-!
# Restricting and gluing paths at a temporal boundary

The end of the prefix and start of the suffix refer to one bank. Agreement
there permits gluing whole frames, even with repeated states or hidden
occurrences. Use `splitFramedEquiv` for fixed observations and `split_cost`
for expanded storage. A shared runner imposes a further compatibility test.
-/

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

/-- Read all state wires at one boundary, including the unique bank at zero ticks. -/
abbrev Slice.atBank {n : Nat} (p : Assignment (B.expand n) M) (k : Fin (n + 1)) :
    B.Bank M := fun s w => p.vertex s (.inr (k, w))

/-- Earlier and later complete assignments with identical banks on the seam. -/
abbrev Slice.SplitAssignments (m n : Nat) :=
  {p : Assignment (B.expand m) M × Assignment (B.expand n) M //
    B.atBank p.1 (Fin.last m) = B.atBank p.2 0}

namespace Slice

variable {B}

/-- Restrict a complete path to the two windows with the same seam bank. -/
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

/-- Join frame sequences while identifying exactly the shared state bank. -/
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

/-- Reassemble matching assignments by reading their glued schedule. -/
def glue {m n : Nat} (p : B.SplitAssignments (M := M) m n) :
    Assignment (B.expand (m + n)) M := B.fromSchedule (glueSchedule p)

/-- Gluing preserves the entire left assignment. -/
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

/-- Gluing preserves the entire right assignment. -/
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

/-- Cutting then rejoining a path preserves occurrence witnesses as well as banks. -/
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

/-- The chronological list of complete tick assignments, with the transition
indices forgotten. These indices can be recovered from the slice readouts. -/
def trajectoryFrames (read : B.Readouts M I O) :
    {ins : List I} → {initial final : B.Bank M} →
      Delayed.Trajectory read.Witness ins initial final → List (Assignment B.openPresentation M)
  | [], _, _, _ => []
  | _ :: _, _, _, ⟨_, _, tick, tail⟩ => tick.val :: trajectoryFrames read tail

/-- Joining complete histories preserves the order of every frame and its hidden occurrences. -/
theorem trajectoryFrames_append (read : B.Readouts M I O)
    {xs ys : List I} {initial mid final : B.Bank M}
    (a : Delayed.Trajectory read.Witness xs initial mid)
    (b : Delayed.Trajectory read.Witness ys mid final) :
    trajectoryFrames read (a.append b) = trajectoryFrames read a ++ trajectoryFrames read b := by
  induction xs generalizing initial with
  | nil =>
    obtain ⟨⟨h⟩⟩ := a
    cases h
    rfl
  | cons i xs ih =>
    obtain ⟨next, out, tick, tail⟩ := a
    simp only [Delayed.Trajectory.append, trajectoryFrames, List.cons_append, ih]

theorem trajectoryFrames_injective (read : B.Readouts M I O)
    (ins : List I) (initial final : B.Bank M) :
    Function.Injective (trajectoryFrames read (ins := ins) (initial := initial) (final := final)) := by
  induction ins generalizing initial with
  | nil =>
    rintro ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ _
    rfl
  | cons i ins ih =>
    rintro ⟨next, out, tick, tail⟩ ⟨next', out', tick', tail'⟩ h
    obtain ⟨hTick, hTail⟩ := List.cons.inj h
    have hn := tick.property.2.1.symm.trans
      ((congrArg (fun p => B.readBank M p true) hTick).trans tick'.property.2.1)
    have ho := tick.property.2.2.2.symm.trans
      ((congrArg read.output hTick).trans tick'.property.2.2.2)
    subst next'
    subst out'
    have ht : tick = tick' := Subtype.ext hTick
    subst tick'
    have he := ih _ hTail
    subst tail'
    rfl

/-- Read an indexed trajectory into the delayed list presentation. The tail
uses the successor indices of the same supplied tick assignments. -/
def IndexedTrajectory.toDelayed (read : B.Readouts M I O) :
    (ins : List I) → {outs : Fin ins.length → O} → {initial final : B.Bank M} →
      IndexedTrajectory read (fun k => ins.get k) outs initial final →
        Delayed.Trajectory read.Witness ins initial final
  | [], _, _, _, p => ⟨⟨p.first.symm.trans p.last⟩⟩
  | _ :: ins, _, _, _, p =>
    ⟨p.bank (Fin.succ 0), _, ⟨(p.tick 0).val,
      (p.tick 0).property.1.trans p.first, (p.tick 0).property.2⟩,
      toDelayed read ins p.tail⟩

theorem IndexedTrajectory.toDelayed_frames (read : B.Readouts M I O)
    (ins : List I) (outs : Fin ins.length → O) (initial final : B.Bank M)
    (p : IndexedTrajectory read (fun k => ins.get k) outs initial final) :
    trajectoryFrames read (p.toDelayed read ins) = List.ofFn (fun k => (p.tick k).val) := by
  induction ins generalizing initial with
  | nil =>
    conv_rhs => rw [List.ofFn_zero]
    rfl
  | cons i ins ih =>
    conv_rhs => rw [List.ofFn_succ]
    change (p.tick 0).val :: trajectoryFrames read (p.tail.toDelayed read ins) = _
    rw [ih]
    rfl

theorem IndexedTrajectory.toDelayed_outputs (read : B.Readouts M I O)
    (ins : List I) (outs : Fin ins.length → O) (initial final : B.Bank M)
    (p : IndexedTrajectory read (fun k => ins.get k) outs initial final) :
    (p.toDelayed read ins).outputs = List.ofFn outs := by
  induction ins generalizing initial with
  | nil => rw [List.ofFn_zero]; rfl
  | cons i ins ih =>
    rw [List.ofFn_succ]
    change outs 0 :: (p.tail.toDelayed read ins).outputs = _
    rw [ih]
    rfl

section WitnessSplit

variable {I O : Type*} (read : B.Readouts M I O)

/-- Fix the outer banks and both observations at every tick. -/
abbrev FramedAssignments {n : Nat} (ins : Fin n → I) (outs : Fin n → O)
    (initial final : B.Bank M) :=
  {p : Assignment (B.expand n) M //
    B.atBank p 0 = initial ∧ B.atBank p (Fin.last n) = final ∧
      ∀ k, read.input (p.restrict (B.include k)) = ins k ∧
        read.output (p.restrict (B.include k)) = outs k}

/-- Split an indexed trajectory at its actual middle bank, preserving each tick fibre. -/
def IndexedTrajectory.splitAt {m n : Nat}
    {xs : Fin m → I} {ys : Fin n → I} {us : Fin m → O} {vs : Fin n → O}
    {initial final : B.Bank M}
    (p : IndexedTrajectory read (Fin.addCases xs ys) (Fin.addCases us vs) initial final) :
    Σ mid, IndexedTrajectory read xs us initial mid × IndexedTrajectory read ys vs mid final :=
  ⟨p.bank (Fin.last m |>.castLE (by omega)),
    { bank := fun k => p.bank (k.castLE (by omega))
      first := p.first
      last := rfl
      tick := fun k => ⟨(p.tick (k.castAdd n)).val, by
        have ha : (k.castAdd n).castSucc = k.castSucc.castLE (by omega) := Fin.ext rfl
        have hb : (k.castAdd n).succ = k.succ.castLE (by omega) := Fin.ext rfl
        simpa only [Fin.addCases_left, ha, hb] using (p.tick (k.castAdd n)).property⟩ },
    { bank := fun k => p.bank (k.natAdd m)
      first := by congr 1
      last := by exact p.last
      tick := fun k => ⟨(p.tick (k.natAdd m)).val, by
        have ha : (k.natAdd m).castSucc = k.castSucc.natAdd m := Fin.ext rfl
        have hb : (k.natAdd m).succ = k.succ.natAdd m := Fin.ext (by simp [Fin.natAdd]; omega)
        simpa only [Fin.addCases_right, ha, hb] using (p.tick (k.natAdd m)).property⟩ }⟩

/-- Convert to a delayed trajectory along a specified identification of the
list input order with the indexed input order. -/
def IndexedTrajectory.toDelayedOf {n : Nat} {inputs : Fin n → I} {outs : Fin n → O}
    {initial final : B.Bank M} (p : IndexedTrajectory read inputs outs initial final)
    (ins : List I) (len : ins.length = n)
    (input_eq : ∀ j : Fin ins.length, inputs (j.cast len) = ins.get j) :
    Delayed.Trajectory read.Witness ins initial final := by
  subst n
  have h : inputs = fun j => ins.get j := funext input_eq
  subst inputs
  exact p.toDelayed read ins

theorem IndexedTrajectory.toDelayedOf_frames {n : Nat} {inputs : Fin n → I}
    {outs : Fin n → O} {initial final : B.Bank M} (p : IndexedTrajectory read inputs outs initial final)
    (ins : List I) (len : ins.length = n)
    (input_eq : ∀ j : Fin ins.length, inputs (j.cast len) = ins.get j) :
    trajectoryFrames read (p.toDelayedOf read ins len input_eq) =
      List.ofFn (fun k => (p.tick k).val) := by
  subst n
  have h : inputs = fun j => ins.get j := funext input_eq
  subst inputs
  exact p.toDelayed_frames read ins outs initial final

theorem appendInputOrder (xs ys : List I) (j : Fin (xs ++ ys).length) :
    Fin.addCases (fun k => xs.get k) (fun k => ys.get k) (j.cast List.length_append) =
      (xs ++ ys).get j := by
  let k := j.cast List.length_append
  have hj : k.cast List.length_append.symm = j := rfl
  rw [← hj]
  change Fin.addCases (fun k => xs.get k) (fun k => ys.get k) k =
    (xs ++ ys).get (k.cast List.length_append.symm)
  cases k using Fin.addCases with
  | left i =>
    rw [Fin.addCases_left]
    exact (List.getElem_append_left i.isLt).symm
  | right i =>
    rw [Fin.addCases_right]
    have h := List.getElem_append_right (as := xs) (bs := ys)
      (i := xs.length + i.val) (by omega) (h₂ := by simp)
    change ys[i.val] = (xs ++ ys)[xs.length + i.val]
    simpa only [Nat.add_sub_cancel_left] using h.symm

/-- The existing delayed list split agrees with the actual indexed split.
Faithfulness of the ordered frame list upgrades the append comparison to
equality of trajectories in the specified endpoint fibre. -/
theorem IndexedTrajectory.splitAt_delayed {xs ys : List I}
    {us : Fin xs.length → O} {vs : Fin ys.length → O} {initial final : B.Bank M}
    (p : IndexedTrajectory read
      (Fin.addCases (fun k => xs.get k) (fun k => ys.get k))
      (Fin.addCases us vs) initial final) :
    let halves := p.splitAt read
    Delayed.Trajectory.split xs (p.toDelayedOf read (xs ++ ys) List.length_append (appendInputOrder xs ys)) =
      ⟨halves.1, halves.2.1.toDelayed read xs, halves.2.2.toDelayed read ys⟩ := by
  dsimp only
  rw [← Delayed.Trajectory.split_append (IndexedTrajectory.toDelayed read xs (p.splitAt read).2.1)
    (IndexedTrajectory.toDelayed read ys (p.splitAt read).2.2)]
  congr 1
  apply trajectoryFrames_injective read (xs ++ ys) initial final
  rw [IndexedTrajectory.toDelayedOf_frames, trajectoryFrames_append,
    IndexedTrajectory.toDelayed_frames, IndexedTrajectory.toDelayed_frames]
  exact (List.ofFn_add (n := xs.length) (m := ys.length) (f := fun k => (p.tick k).val))

/-- Restriction on actual framed assignment fibres. The common endpoint is
the shared bank from syntax gluing. -/
def splitFramed {m n : Nat}
    {xs : Fin m → I} {ys : Fin n → I} {us : Fin m → O} {vs : Fin n → O}
    {initial final : B.Bank M}
    (p : FramedAssignments read (Fin.addCases xs ys) (Fin.addCases us vs) initial final) :
    Σ mid, FramedAssignments read xs us initial mid × FramedAssignments read ys vs mid final :=
  ⟨B.atBank (split p.val).val.1 (Fin.last m),
    ⟨(split p.val).val.1, p.property.1, rfl, fun k => by
      have h := B.prefix_frame (Nat.le_add_right m n) p.val k
      change ((split p.val).val.1.restrict (B.include k)) = p.val.restrict (B.include (k.castAdd n)) at h
      rw [h]
      simpa only [Fin.addCases_left] using p.property.2.2 (k.castAdd n)⟩,
    ⟨(split p.val).val.2, (split p.val).property.symm, p.property.2.1, fun k => by
      have h := B.suffix_frame p.val k
      change ((split p.val).val.2.restrict (B.include k)) = p.val.restrict (B.include (k.natAdd m)) at h
      rw [h]
      simpa only [Fin.addCases_right] using p.property.2.2 (k.natAdd m)⟩⟩

/-- Whole-assignment restriction commutes with trajectory restriction on banks
and complete tick assignments, including occurrence values. -/
theorem splitFramed_commutes {m n : Nat}
    {xs : Fin m → I} {ys : Fin n → I} {us : Fin m → O} {vs : Fin n → O}
    {initial final : B.Bank M}
    (p : FramedAssignments read (Fin.addCases xs ys) (Fin.addCases us vs) initial final) :
    let q := splitFramed read p
    IndexedTrajectory.splitAt read (expandedTrajectoryEquiv read _ _ initial final p) =
      ⟨q.1, expandedTrajectoryEquiv read xs us initial q.1 q.2.1,
        expandedTrajectoryEquiv read ys vs q.1 final q.2.2⟩ := by
  apply congrArg (Sigma.mk _)
  apply Prod.ext
  · apply IndexedTrajectory.ext_frames
    · rfl
    · intro k
      exact (B.prefix_frame (Nat.le_add_right m n) p.val k).symm
  · apply IndexedTrajectory.ext_frames
    · rfl
    · intro k
      exact (B.suffix_frame p.val k).symm

/-- The whole-assignment commuting square for the existing delayed list split.
The right side uses the actual syntax restrictions and their shared bank. -/
theorem splitFramed_delayed {xs ys : List I}
    {us : Fin xs.length → O} {vs : Fin ys.length → O} {initial final : B.Bank M}
    (p : FramedAssignments read
      (Fin.addCases (fun k => xs.get k) (fun k => ys.get k))
      (Fin.addCases us vs) initial final) :
    let q := splitFramed read p
    Delayed.Trajectory.split xs ((expandedTrajectoryEquiv read _ _ initial final p).toDelayedOf
      read (xs ++ ys) List.length_append (appendInputOrder xs ys)) =
      ⟨q.1, (expandedTrajectoryEquiv read _ _ initial q.1 q.2.1).toDelayed read xs,
        (expandedTrajectoryEquiv read _ _ q.1 final q.2.2).toDelayed read ys⟩ := by
  dsimp only
  rw [IndexedTrajectory.splitAt_delayed, splitFramed_commutes]

/-- Gluing is inverse to restriction on the framed fibres. No local witness
uniqueness or deterministic runner is needed. -/
def splitFramedEquiv {m n : Nat}
    (xs : Fin m → I) (ys : Fin n → I) (us : Fin m → O) (vs : Fin n → O)
    (initial final : B.Bank M) :
    FramedAssignments read (Fin.addCases xs ys) (Fin.addCases us vs) initial final ≃
      Σ mid, FramedAssignments read xs us initial mid × FramedAssignments read ys vs mid final where
  toFun := splitFramed read
  invFun q := by
    let pair : B.SplitAssignments (M := M) m n :=
      ⟨(q.2.1.val, q.2.2.val), q.2.1.property.2.1.trans q.2.2.property.1.symm⟩
    refine ⟨glue pair, ?_, ?_, ?_⟩
    · have h := congrArg (fun a => B.atBank a 0) (glue_prefix pair)
      exact h.trans q.2.1.property.1
    · have h := congrArg (fun a => B.atBank a (Fin.last n)) (glue_suffix pair)
      exact h.trans q.2.2.property.2.1
    · intro k
      cases k using Fin.addCases with
      | left k =>
        have h := B.prefix_frame (Nat.le_add_right m n) (glue pair) k
        change ((glue pair).restrict (B.prefix _)).restrict (B.include k) = (glue pair).restrict (B.include (k.castAdd n)) at h
        rw [glue_prefix pair] at h
        dsimp [pair] at h
        rw [← h]
        simpa only [Fin.addCases_left] using q.2.1.property.2.2 k
      | right k =>
        have h := B.suffix_frame (glue pair) k
        change ((glue pair).restrict (B.suffix m n)).restrict (B.include k) = (glue pair).restrict (B.include (k.natAdd m)) at h
        rw [glue_suffix pair] at h
        dsimp [pair] at h
        rw [← h]
        simpa only [Fin.addCases_right] using q.2.2.property.2.2 k
  left_inv p := Subtype.ext (glue_split p.val)
  right_inv q := by
    let forget : (Σ mid, FramedAssignments read xs us initial mid ×
        FramedAssignments read ys vs mid final) →
        Assignment (B.expand m) M × Assignment (B.expand n) M :=
      fun z => (z.2.1.val, z.2.2.val)
    have inj : Function.Injective forget := by
      rintro ⟨u, a, b⟩ ⟨v, c, d⟩ e
      have ha := congrArg Prod.fst e
      have hb := congrArg Prod.snd e
      change a.val = c.val at ha
      change b.val = d.val at hb
      have huv := a.property.2.1.symm.trans
        ((congrArg (fun z => B.atBank z (Fin.last m)) ha).trans c.property.2.1)
      subst v
      exact congrArg (Sigma.mk u) (Prod.ext (Subtype.ext ha) (Subtype.ext hb))
    apply inj
    exact Prod.ext (glue_prefix _) (glue_suffix _)

end WitnessSplit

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
