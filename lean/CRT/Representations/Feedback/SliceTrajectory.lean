module

public import CRT.Representations.Feedback.TimeExpansion
public import CRT.Execution.Feedback.Delayed

/-!
# Reading a static assignment as a trajectory

Fix input and output sequences and both endpoints. Each frame must witness
the specified ports and neighbouring banks. Use `Slice.expandedTrajectoryEquiv`
to transport complete witnesses. Choosing a deterministic realisation can
select just one of several assignments with identical observations.
-/

@[expose] public section

namespace Incidence.TimeExpansion

variable {S : Signature} (B : Slice S) (M : Model S)

/-- A simultaneous value for every state wire, sorted by its vertex type. -/
abbrev Slice.Bank := (s : S.VSort) → B.StateWire s → M.Vertex s

/-- Extract the previous (false) or successor (true) boundary of a frame. -/
def Slice.readBank (p : Assignment B.openPresentation M) (next : Bool) : B.Bank M :=
  fun s w => p.vertex s (.inr (next, w))

/-- Designate input and output observations of a full slice assignment. -/
structure Slice.Readouts (I O : Type*) where
  input : Assignment B.openPresentation M → I
  output : Assignment B.openPresentation M → O

variable {B M} {I O : Type*}

/-- Keep the whole frame together with its boundary and observation equations. -/
def Slice.Readouts.Witness (read : B.Readouts M I O)
    (input : I) (before after : B.Bank M) (output : O) :=
  {p : Assignment B.openPresentation M //
    B.readBank M p false = before ∧ B.readBank M p true = after ∧
      read.input p = input ∧ read.output p = output}

namespace Slice

/-- A trajectory indexed by actual ticks and banks of an expanded presentation.
The two external ports and both endpoint banks are prescribed. -/
structure IndexedTrajectory (read : B.Readouts M I O) {n : Nat}
    (inputs : Fin n → I) (outputs : Fin n → O) (initial final : B.Bank M) where
  bank : Fin (n + 1) → B.Bank M
  first : bank 0 = initial
  last : bank (Fin.last n) = final
  tick : ∀ k, read.Witness (inputs k) (bank k.castSucc) (bank k.succ) (outputs k)

/-- Impose both endpoints and all external observations on a schedule. -/
def ConstrainedSchedule (read : B.Readouts M I O) {n : Nat}
    (inputs : Fin n → I) (outputs : Fin n → O) (initial final : B.Bank M) :=
  {p : B.Schedule n M //
    (fun s w => p.state s 0 w) = initial ∧ (fun s w => p.state s (Fin.last n) w) = final ∧
      ∀ k, read.input (p.frame k) = inputs k ∧ read.output (p.frame k) = outputs k}

/-- Regroup the schedule constraints into a witness at each tick. -/
def scheduleTrajectoryEquiv (read : B.Readouts M I O) {n : Nat}
    (inputs : Fin n → I) (outputs : Fin n → O) (initial final : B.Bank M) :
    ConstrainedSchedule read inputs outputs initial final ≃
      IndexedTrajectory read inputs outputs initial final where
  toFun p :=
    { bank := fun k s w => p.val.state s k w
      first := p.property.1
      last := p.property.2.1
      tick := fun k => ⟨p.val.frame k, funext fun s => funext (p.val.previous k s),
        funext fun s => funext (p.val.next k s), p.property.2.2 k⟩ }
  invFun p :=
    ⟨{ state := fun s k w => p.bank k s w
       frame := fun k => (p.tick k).val
       previous := fun k s w => congrArg (fun b : B.Bank M => b s w) (p.tick k).property.1
       next := fun k s w => congrArg (fun b : B.Bank M => b s w) (p.tick k).property.2.1 },
       p.first, p.last, fun k => (p.tick k).property.2.2⟩
  left_inv p := by
    apply Subtype.ext
    exact Schedule.ext B rfl rfl
  right_inv p := by
    cases p
    rfl

/-- Impose the schedule constraints directly on expanded assignments. -/
def expandedTrajectoryEquiv (read : B.Readouts M I O) {n : Nat}
    (inputs : Fin n → I) (outputs : Fin n → O) (initial final : B.Bank M) :
    {p : Assignment (B.expand n) M //
        (fun s w => p.vertex s (.inr (0, w))) = initial ∧
        (fun s w => p.vertex s (.inr (Fin.last n, w))) = final ∧
        ∀ k, read.input (p.restrict (B.include k)) = inputs k ∧
          read.output (p.restrict (B.include k)) = outputs k} ≃
      IndexedTrajectory read inputs outputs initial final :=
  (Equiv.subtypeEquiv (B.assignmentEquiv n M) (fun _ => Iff.rfl)).trans
    (scheduleTrajectoryEquiv read inputs outputs initial final)

namespace IndexedTrajectory

variable {read : B.Readouts M I O} {n : Nat}
  {inputs : Fin n → I} {outputs : Fin n → O} {initial final : B.Bank M}

def tail {inputs : Fin (n + 1) → I} {outputs : Fin (n + 1) → O}
    (p : IndexedTrajectory read inputs outputs initial final) :
    IndexedTrajectory read (inputs ∘ Fin.succ) (outputs ∘ Fin.succ)
      (p.bank (Fin.succ 0)) final where
  bank k := p.bank k.succ
  first := rfl
  last := p.last
  tick k := p.tick k.succ

def prepend {mid : B.Bank M} (i : I) (o : O)
    (step : read.Witness i initial mid o)
    (rest : IndexedTrajectory read inputs outputs mid final) :
    IndexedTrajectory read (Fin.cons i inputs) (Fin.cons o outputs) initial final where
  bank := Fin.cons initial rest.bank
  first := rfl
  last := rest.last
  tick := Fin.cases
    (⟨step.val, step.property.1, step.property.2.1.trans rest.first.symm, step.property.2.2⟩)
    (fun k => ⟨(rest.tick k).val, by
      simpa only [Fin.cons_succ, ← Fin.succ_castSucc] using (rest.tick k).property⟩)

def peel (p : IndexedTrajectory read (Fin.cons (α := fun _ => I) i inputs)
    (Fin.cons (α := fun _ => O) o outputs) initial final) :
    Σ mid, read.Witness i initial mid o × IndexedTrajectory read inputs outputs mid final :=
  ⟨p.bank (Fin.succ 0), ⟨(p.tick 0).val, (p.tick 0).property.1.trans p.first, (p.tick 0).property.2⟩,
    by simpa only [Function.comp_def, Fin.cons_succ] using p.tail⟩

theorem ext_frames (p q : IndexedTrajectory read inputs outputs initial final)
    (banks : p.bank = q.bank) (frames : ∀ k, (p.tick k).val = (q.tick k).val) : p = q := by
  cases p with
  | mk p pf pl pt =>
    cases q with
    | mk q qf ql qt =>
      dsimp at banks frames
      subst q
      have : pt = qt := funext fun k => Subtype.ext (frames k)
      subst qt
      rfl

def consEquiv (i : I) (o : O) :
    IndexedTrajectory read (Fin.cons i inputs) (Fin.cons o outputs) initial final ≃
      Σ mid, read.Witness i initial mid o × IndexedTrajectory read inputs outputs mid final where
  toFun := peel
  invFun p := prepend i o p.2.1 p.2.2
  left_inv p := by
    apply ext_frames
    · funext k
      cases k using Fin.cases with
      | zero => exact p.first.symm
      | succ j => rfl
    · intro k
      cases k using Fin.cases with
      | zero => rfl
      | succ j => rfl
  right_inv p := by
    obtain ⟨mid, step, rest⟩ := p
    cases rest with
    | mk bank first last tick =>
      subst mid
      rfl

def listConsEquiv (ins : List I) (outs : List O) (i : I) (o : O)
    (initial final : B.Bank M) :
    (Σ mid, read.Witness i initial mid o ×
      {t : Delayed.Trajectory read.Witness ins mid final // t.outputs = outs}) ≃
      {t : Delayed.Trajectory read.Witness (i :: ins) initial final // t.outputs = o :: outs} where
  toFun p := ⟨⟨p.1, o, p.2.1, p.2.2.val⟩, congrArg (o :: ·) p.2.2.property⟩
  invFun p := by
    obtain ⟨⟨mid, output, tick, rest⟩, eq⟩ := p
    change output :: rest.outputs = o :: outs at eq
    obtain ⟨rfl, tail⟩ := List.cons.inj eq
    exact ⟨mid, tick, ⟨rest, tail⟩⟩
  left_inv p := by
    obtain ⟨mid, tick, rest, eq⟩ := p
    rfl
  right_inv p := by
    obtain ⟨⟨mid, output, tick, rest⟩, eq⟩ := p
    change output :: rest.outputs = o :: outs at eq
    obtain ⟨rfl, tail⟩ := List.cons.inj eq
    rfl

def zeroEquiv (input : Fin 0 → I) (output : Fin 0 → O) (initial final : B.Bank M) :
    IndexedTrajectory read input output initial final ≃
      {t : Delayed.Trajectory read.Witness [] initial final // t.outputs = []} where
  toFun p := ⟨⟨⟨p.first.symm.trans p.last⟩⟩, rfl⟩
  invFun p := ⟨fun _ => initial, rfl, p.val.down.down, fun k => k.elim0⟩
  left_inv p := by
    apply ext_frames
    · funext k
      have hk : k = 0 := Fin.eq_zero k
      exact hk ▸ p.first.symm
    · intro k; exact k.elim0
  right_inv p := by
    obtain ⟨⟨⟨h⟩⟩, _⟩ := p
    cases h
    rfl

/-- The finite tick families and list trajectories encode the same complete
witnesses. The result retains the output order as a fibre condition. -/
def listEquiv (ins : List I) (outs : Fin ins.length → O) (initial final : B.Bank M) :
    IndexedTrajectory read (fun k => ins.get k) outs initial final ≃
      {t : Delayed.Trajectory read.Witness ins initial final // t.outputs = List.ofFn outs} :=
  match ins with
  | [] => zeroEquiv _ _ initial final
  | i :: ins => by
    let tailOut : Fin ins.length → O := outs ∘ Fin.succ
    have ho : Fin.cons (outs 0) tailOut = outs := by
      funext k
      cases k using Fin.cases <;> rfl
    have hi : Fin.cons i (fun k => ins.get k) = (fun k => (i :: ins).get k) := by
      funext k
      cases k using Fin.cases <;> rfl
    rw [← ho, ← hi, List.ofFn_succ]
    exact (consEquiv i (outs 0)).trans
      ((Equiv.sigmaCongrRight fun mid => Equiv.prodCongr (Equiv.refl _)
        (listEquiv ins tailOut mid final)).trans (listConsEquiv ins _ i _ initial final))

end IndexedTrajectory

/-- Restrict the designated tick readouts and banks of an actual expanded
assignment, and compare the result to the list trajectory with those outputs. -/
def expandedListEquiv (read : B.Readouts M I O) (ins : List I)
    (outs : Fin ins.length → O) (initial final : B.Bank M) :
    {p : Assignment (B.expand ins.length) M //
        (fun s w => p.vertex s (.inr (0, w))) = initial ∧
        (fun s w => p.vertex s (.inr (Fin.last ins.length, w))) = final ∧
        ∀ k, read.input (p.restrict (B.include k)) = ins.get k ∧
          read.output (p.restrict (B.include k)) = outs k} ≃
      {t : Delayed.Trajectory read.Witness ins initial final // t.outputs = List.ofFn outs} :=
  (expandedTrajectoryEquiv read _ outs initial final).trans
    (IndexedTrajectory.listEquiv ins outs initial final)

section Deterministic

variable {J Q : Type} {S₀ : Signature.{0}} {B₀ : Slice.{0,0} S₀}
    {M₀ : Model.{0,0} S₀}

/-- Determinism is supplied by a map from each actual slice fibre to the
corresponding transition witness. The finite presentation can still have
several internal witnesses for the same update. -/
theorem run_of_trajectory (read : B₀.Readouts M₀ J Q)
    (step : Delayed.Step J (B₀.Bank M₀) Q)
    (valid : ∀ i s t o, read.Witness i s t o → Delayed.Step.Witness step i s t o)
    {ins : List J} {initial final : B₀.Bank M₀}
    (p : Delayed.Trajectory read.Witness ins initial final) :
    Delayed.Step.run step ins initial = (final, p.outputs) := by
  simpa only [Delayed.Trajectory.outputs_mapWitness] using
    Delayed.Step.trajectory_run step (p.mapWitness valid)

theorem observe_of_trajectory (read : B₀.Readouts M₀ J Q)
    (step : Delayed.Step J (B₀.Bank M₀) Q)
    (valid : ∀ i s t o, read.Witness i s t o → Delayed.Step.Witness step i s t o)
    {ins : List J} {initial final : B₀.Bank M₀}
    (p : Delayed.Trajectory read.Witness ins initial final)
    (observer : Instrumentation.EventObserver Q) (start : observer.State) :
    Instrumentation.runObserved (Delayed.Step.eventStep step) observer ins.length
      (ins, initial) start = (([], final), p.outputs.foldl observer.observe start) := by
  rw [Delayed.Step.runObserved_eq, run_of_trajectory read step valid p]

/-- If every declared transition has a supplied realizing slice assignment,
the actual runner admits an expanded witness for every finite input list.
The realization may select among several internal choices. -/
theorem expanded_runner_exists (read : B₀.Readouts M₀ J Q)
    (step : Delayed.Step J (B₀.Bank M₀) Q)
    (realize : ∀ i s t o, Delayed.Step.Witness step i s t o → read.Witness i s t o)
    (ins : List J) (initial : B₀.Bank M₀) :
    ∃ p : Assignment (B₀.expand ins.length) M₀,
      (fun s w => p.vertex s (.inr (0, w))) = initial ∧
      (fun s w => p.vertex s (.inr (Fin.last ins.length, w))) = (Delayed.Step.run step ins initial).1 ∧
      (∀ k, read.input (p.restrict (B₀.include k)) = ins.get k) ∧
      List.ofFn (fun k => read.output (p.restrict (B₀.include k))) =
        (Delayed.Step.run step ins initial).2 := by
  let trace := Delayed.Step.trace step ins initial
  let outs (k : Fin ins.length) := trace.outputs.get (k.cast trace.outputs_length.symm)
  have ho : List.ofFn outs = trace.outputs := by
    unfold outs
    let rec listed (xs : List Q) {n : Nat} (h : n = xs.length) :
        List.ofFn (fun k : Fin n => xs.get (k.cast h)) = xs := by
      cases h
      exact List.ofFn_getElem
    exact listed _ trace.outputs_length.symm
  let lift := trace.mapWitness realize
  have hl : lift.outputs = List.ofFn outs := by
    rw [ho]
    exact Delayed.Trajectory.outputs_mapWitness realize trace
  let p := (expandedListEquiv read ins outs initial _).symm ⟨lift, hl⟩
  refine ⟨p.val, p.property.1, p.property.2.1, fun k => (p.property.2.2 k).1, ?_⟩
  rw [show (fun k => read.output (p.val.restrict (B₀.include k))) = outs from
    funext fun k => (p.property.2.2 k).2, ho]
  exact Delayed.Step.trace_outputs step ins initial

end Deterministic

end Slice

end Incidence.TimeExpansion
