module

public import CRT.Examples.Feedback.ExecutionBridge
public import CRT.Representations.Feedback.TemporalSplit
public import CRT.Analytic.Feedback.QuadraticBranches

/-!
# Regression tests for temporal composition

The toggle carries an occurrence tag invisible in the state and output.
Split a two-tick assignment to see the tag survive and compare with the
deterministic trace. These controls also test mismatched and empty pieces.
-/

@[expose] public section

namespace Incidence.FeedbackControls

open TimeExpansion Delayed

/-- Toggle the prior bit precisely on true input. -/
abbrev signal (input prior : Bool) : Bool := if input then !prior else prior

/-- Store input, prior state and a free tag while exposing only state ports. -/
abbrev taggedGate : Model sig where
  Vertex _ := Bool
  Occurrence _ := Bool × Bool × Bool
  port _ i w := if i = 0 then w.2.1 else signal w.1 w.2.1

/-- Read input from the occurrence and output from the successor wire. -/
abbrev taggedReadouts : toggleSlice.Readouts taggedGate Bool Bool :=
  ⟨fun p => (p.occurrence () ()).1, fun p => p.vertex () (.inr (true, ()))⟩

/-- Fill the single state wire with the given bit. -/
abbrev taggedBank (b : Bool) : toggleSlice.Bank taggedGate := fun _ _ => b

/-- Return the updated bank and its bit, forgetting the occurrence tag. -/
abbrev taggedStep : Step Bool (toggleSlice.Bank taggedGate) Bool :=
  fun input state =>
    let next := signal input (state () ())
    (taggedBank next, next)

/-- The spare tag is a real occurrence value and is absent from the
deterministic state and output. -/
def taggedTick (tag input : Bool) (prior : toggleSlice.Bank taggedGate) :
    taggedReadouts.Witness input prior (taggedStep input prior).1 (taggedStep input prior).2 :=
  ⟨{ vertex := fun _ v => match v with
        | .inl e => e.elim
        | .inr (side, _) => if side then signal input (prior () ()) else prior () ()
     occurrence := fun _ _ => (input, prior () (), tag)
     port := by
       intro _ i _
       change (if i != 0 then signal input (prior () ()) else prior () ()) =
         (if i = 0 then prior () () else signal input (prior () ()))
       by_cases h : i = 0 <;> simp [h] },
    by funext s w; cases s; cases w; rfl, rfl, rfl, rfl⟩

def realizeTagged (tag input : Bool) (prior next : toggleSlice.Bank taggedGate) (output : Bool)
    (p : Step.Witness taggedStep input prior next output) :
    taggedReadouts.Witness input prior next output := by
  obtain ⟨h⟩ := p
  have hs := congrArg Prod.fst h
  have ho := congrArg Prod.snd h
  change (taggedStep input prior).1 = next at hs
  change (taggedStep input prior).2 = output at ho
  rw [← hs, ← ho]
  exact taggedTick tag input prior

theorem distinct_tagged_witnesses (input : Bool) (prior : toggleSlice.Bank taggedGate) :
    taggedTick false input prior ≠ taggedTick true input prior := by
  intro h
  have tags := congrArg (fun p => (p.val.occurrence () ()).2.2) h
  exact Bool.noConfusion tags

theorem varying_inputs_have_actual_expansion :
    ∃ p : Assignment (toggleSlice.expand 3) taggedGate,
      toggleSlice.atBank p 0 = taggedBank false ∧
      toggleSlice.atBank p (Fin.last 3) = taggedBank false ∧
      List.ofFn (fun k => taggedReadouts.output (p.restrict (toggleSlice.include k))) =
        [true, true, false] := by
  obtain ⟨p, start, finish, _, outputs⟩ := Slice.expanded_runner_exists taggedReadouts taggedStep
    (realizeTagged true) [true, false, true] (taggedBank false)
  exact ⟨p, start, finish, outputs⟩

theorem toggle_split_middle :
    let halves := Slice.splitEquiv (B := toggleSlice) (M := gates Bool.not) 1 1 toggleExpanded
    toggleSlice.atBank halves.val.1 (Fin.last 1) () () = true ∧
      toggleSlice.atBank halves.val.2 0 () () = true := ⟨rfl, rfl⟩

/-- A one-tick whole assignment with a chosen occurrence tag. -/
def taggedExpansion (tag input : Bool) (prior : toggleSlice.Bank taggedGate) :
    Slice.FramedAssignments taggedReadouts (fun k => [input].get k)
      (fun _ => (taggedStep input prior).2) prior (taggedStep input prior).1 :=
  (Slice.expandedTrajectoryEquiv taggedReadouts _ _ _ _).symm
    { bank := Fin.cons prior (fun _ => (taggedStep input prior).1)
      first := rfl
      last := rfl
      tick := fun k => by
        have hk : k = 0 := Fin.eq_zero k
        subst k
        exact taggedTick tag input prior }

def taggedPair (tag : Bool) :=
  (Slice.splitFramedEquiv taggedReadouts
    (fun k => [true].get k) (fun k => [false].get k)
    (fun _ => true) (fun _ => true) (taggedBank false) (taggedBank true)).symm
      ⟨taggedBank true, taggedExpansion tag true (taggedBank false),
        taggedExpansion true false (taggedBank true)⟩

/-- Two actual two-tick whole witnesses have identical ordered readouts and
banks. The commuting comparison retains their distinct prefix occurrences. -/
theorem tagged_whole_split_retains_occurrence (tag : Bool) :
    let p := taggedPair tag
    let t := (Slice.expandedTrajectoryEquiv taggedReadouts _ _ _ _ p).toDelayedOf
      taggedReadouts ([true] ++ [false]) List.length_append
      (Slice.appendInputOrder [true] [false])
    let halves := Trajectory.split [true] t
    (Slice.trajectoryFrames taggedReadouts halves.2.1).map
      (fun a => (a.occurrence () ()).2.2) = [tag] ∧
    (Slice.trajectoryFrames taggedReadouts halves.2.2).map
      (fun a => (a.occurrence () ()).2.2) = [true] := by
  dsimp only
  rw [Slice.splitFramed_delayed]
  exact ⟨rfl, rfl⟩

theorem tagged_incompatible_middle :
    ¬ ∃ pair : toggleSlice.SplitAssignments (M := taggedGate) 1 1,
      pair.val.1 = (taggedExpansion false true (taggedBank false)).val ∧
      pair.val.2 = (taggedExpansion true false (taggedBank false)).val := by
  rintro ⟨pair, hp, hs⟩
  have h := pair.property
  rw [hp, hs] at h
  exact Bool.noConfusion (congrFun (congrFun h ()) ())

theorem tagged_zero_prefix (tag : Bool) :
    let p := taggedExpansion tag true (taggedBank false)
    let whole := (Slice.expandedTrajectoryEquiv taggedReadouts _ _ _ _ p).toDelayed taggedReadouts [true]
    (Trajectory.split [] whole).1 = taggedBank false ∧
      (Trajectory.split [] whole).2.2 = whole := ⟨rfl, rfl⟩

theorem tagged_zero_suffix (tag : Bool) :
    let p := taggedExpansion tag true (taggedBank false)
    let whole := (Slice.expandedTrajectoryEquiv taggedReadouts _ _ _ _ p).toDelayed taggedReadouts [true]
    (Trajectory.split [true] (ys := []) whole).1 = taggedBank true ∧
      HEq (Trajectory.split [true] (ys := []) whole).2.1 whole := ⟨rfl, HEq.rfl⟩

theorem tagged_syntax_zero_pieces (tag : Bool) :
    let p := (taggedExpansion tag true (taggedBank false)).val
    (Slice.split (m := 0) (n := 1) p).val.2 = p ∧
      (Slice.split (m := 1) (n := 0) p).val.1 = p := by
  dsimp only
  constructor <;> apply Hom.ext_components
  · funext s v
    rcases v with ⟨k, w⟩ | ⟨k, w⟩
    · exact congrArg (fun j => (taggedExpansion tag true (taggedBank false)).val.vertex s
        (.inl (j, w))) (Fin.ext (Nat.zero_add k.val))
    · exact congrArg (fun j => (taggedExpansion tag true (taggedBank false)).val.vertex s
        (.inr (j, w))) (show k.natAdd 0 = k from Fin.ext (Nat.zero_add k.val))
  · funext r e
    obtain ⟨k, e⟩ := e
    exact congrArg (fun j => (taggedExpansion tag true (taggedBank false)).val.occurrence r
      (j, e)) (Fin.ext (Nat.zero_add k.val))
  · funext s v
    rcases v with ⟨k, w⟩ | ⟨k, w⟩ <;> rfl
  · rfl

def taggedValid (input : Bool) (prior next : toggleSlice.Bank taggedGate) (out : Bool)
    (w : taggedReadouts.Witness input prior next out) :
    Step.Witness taggedStep input prior next out := by
  obtain ⟨p, hprev, hnext, hin, hout⟩ := w
  let gate := p.occurrence () ()
  have before : gate.2.1 = prior () () :=
    (p.port () 0 ()).symm.trans (congrFun (congrFun hprev ()) ())
  have after : signal gate.1 gate.2.1 = next () () :=
    (p.port () 1 ()).symm.trans (congrFun (congrFun hnext ()) ())
  change gate.1 = input at hin
  rw [hin, before] at after
  refine ⟨Prod.ext ?_ ?_⟩
  · funext s wire
    cases s
    cases wire
    exact after
  · exact after.trans ((congrFun (congrFun hnext ()) ()).symm.trans hout)

theorem tagged_pair_run (tag : Bool) :
    let p := taggedPair tag
    let traj := (Slice.expandedTrajectoryEquiv taggedReadouts _ _ _ _ p).toDelayedOf
      taggedReadouts ([true] ++ [false]) List.length_append
      (Slice.appendInputOrder [true] [false])
    Step.run taggedStep [true, false] (taggedBank false) =
      (taggedBank true, traj.outputs) := by
  dsimp only
  exact Slice.run_of_trajectory taggedReadouts taggedStep taggedValid _

end Incidence.FeedbackControls
