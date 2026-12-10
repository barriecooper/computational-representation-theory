module

public import CRT.Examples.Feedback.ExecutionBridge
public import CRT.Representations.Feedback.TemporalSplit
public import CRT.Analytic.Feedback.QuadraticBranches

@[expose] public section

namespace Incidence.FeedbackControls

open TimeExpansion Delayed

abbrev signal (input prior : Bool) : Bool := if input then !prior else prior

abbrev taggedGate : Model sig where
  Vertex _ := Bool
  Occurrence _ := Bool × Bool × Bool
  port _ i w := if i = 0 then w.2.1 else signal w.1 w.2.1

abbrev taggedReadouts : toggleSlice.Readouts taggedGate Bool Bool :=
  ⟨fun p => (p.occurrence () ()).1, fun p => p.vertex () (.inr (true, ()))⟩

abbrev taggedBank (b : Bool) : toggleSlice.Bank taggedGate := fun _ _ => b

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

end Incidence.FeedbackControls
