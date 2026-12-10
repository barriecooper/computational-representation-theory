module

public import CRT.Examples.Feedback.Controls
public import CRT.Representations.Feedback.SliceTrajectory

@[expose] public section

namespace Incidence.FeedbackControls

open Delayed TimeExpansion

abbrev toggleBank (x : Bool) : toggleSlice.Bank (gates Bool.not) := fun _ _ => x

abbrev toggleReadouts : toggleSlice.Readouts (gates Bool.not) Unit Bool :=
  ⟨fun _ => (), fun p => p.vertex () (.inr (true, ()))⟩

abbrev bankToggle : Step Unit (toggleSlice.Bank (gates Bool.not)) Bool :=
  fun _ bank => let next := !(bank () ())
                (toggleBank next, next)

def toggle_fibre_transition (i : Unit) (s t : toggleSlice.Bank (gates Bool.not)) (o : Bool)
    (w : toggleReadouts.Witness i s t o) : Step.Witness bankToggle i s t o := by
  have before : w.val.vertex () (.inr (false, ())) = s () () :=
    congrFun (congrFun w.property.1 ()) ()
  have after : w.val.vertex () (.inr (true, ())) = t () () :=
    congrFun (congrFun w.property.2.1 ()) ()
  have inputPort : w.val.vertex () (.inr (false, ())) = w.val.occurrence () () :=
    w.val.port () 0 ()
  have outputPort : w.val.vertex () (.inr (true, ())) = !(w.val.occurrence () ()) :=
    w.val.port () 1 ()
  have out : w.val.vertex () (.inr (true, ())) = o := w.property.2.2.2
  have next : Bool.not (s () ()) = w.val.vertex () (.inr (true, ())) :=
    congrArg Bool.not (before.symm.trans inputPort) |>.trans outputPort.symm
  refine ⟨Prod.ext ?_ (next.trans out)⟩
  funext sort wire
  cases sort
  cases wire
  exact next.trans after

abbrev toggleExpanded : Assignment (toggleSlice.expand 2) (gates Bool.not) :=
  toggleSlice.fromSchedule toggleSchedule

/-- This trajectory is obtained from an actual expanded presentation
assignment, rather than manufactured from the runner. -/
def expandedToggleTrajectory :
    {p : Trajectory toggleReadouts.Witness [(), ()] (toggleBank false) (toggleBank false) //
      p.outputs = List.ofFn (fun k : Fin 2 => k == 0)} :=
  Slice.expandedListEquiv toggleReadouts [(), ()] (fun k => k == 0)
    (toggleBank false) (toggleBank false) ⟨toggleExpanded, rfl, rfl, by
      intro k
      refine ⟨rfl, ?_⟩
      cases k using Fin.cases with
      | zero => rfl
      | succ k =>
        cases k using Fin.cases with
        | zero => rfl
        | succ k => exact k.elim0⟩

theorem expanded_toggle_runner :
    Step.run bankToggle [(), ()] (toggleBank false) =
      (toggleBank false, expandedToggleTrajectory.val.outputs) :=
  Slice.run_of_trajectory toggleReadouts bankToggle toggle_fibre_transition
    expandedToggleTrajectory.val

theorem expanded_toggle_trace :
    (Instrumentation.runObserved (Step.eventStep bankToggle) (Instrumentation.EventObserver.trace Bool)
      2 ([(), ()], toggleBank false) []).2 = [false, true] := by
  have observed := Slice.observe_of_trajectory toggleReadouts bankToggle toggle_fibre_transition
    expandedToggleTrajectory.val (Instrumentation.EventObserver.trace Bool) []
  rw [expandedToggleTrajectory.property] at observed
  exact congrArg Prod.snd observed

end Incidence.FeedbackControls
