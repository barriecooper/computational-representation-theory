module

public import CRT.Examples.Feedback.Switching

/-!
# Reconstructing an optimal tagged execution

Use `expandedOpt` to turn a dynamic programming result into an optimum
over actual expanded assignments. Each occurrence records the default
issued on that tick. For a suffix starting at a fixed bank, copying the
same assignment from a different incoming default changes only the first
switch cost. This gives a test for safe prefix pruning.
-/

@[expose] public section

namespace Incidence.FeedbackControls.Switching

open TimeExpansion TimeExpansion.PricedPath TimeExpansion.Replacement Delayed

/-- Visible bank of the tagged slice. -/
abbrev Bank := toggleSlice.Bank taggedGate

/-- The deterministic trace emits exactly one bit per input. -/
theorem outLen (xs : List Bool) (s : Bank) :
    (Step.run taggedStep xs s).2.length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih => simp [Step.run,ih]

/-- Required observations in time order, independent of the defaults. -/
def visible (xs : List Bool) (s : Bank) (k : Fin xs.length) :=
  (Step.run taggedStep xs s).2.get (k.cast (outLen xs s).symm)

private theorem visible_eq (xs : List Bool) (s : Bank) :
    List.ofFn (visible xs s) = (Step.run taggedStep xs s).2 := by
  apply List.ext_get
  · simp [outLen]
  · intro n h g
    simp [visible]

/-- Full incidence witnesses with the prescribed initial bank, deterministic
final bank and all input and output observations fixed. -/
abbrev Frame (xs : List Bool) (s : Bank) :=
  Slice.FramedAssignments taggedReadouts (fun k => xs.get k) (visible xs s)
    s (Step.run taggedStep xs s).1

/-- Read the installed defaults from complete tick occurrences, in order. -/
def tags {xs : List Bool} {s t : Bank}
    (u : Trajectory taggedReadouts.Witness xs s t) :=
  (Slice.trajectoryFrames taggedReadouts u).map (fun a => (a.occurrence () ()).2.2)

/-- Extract a schedule from an expanded assignment via the framed equivalence. -/
def word {xs : List Bool} {s : Bank} (a : Frame xs s) :=
  tags ((Slice.expandedListEquiv taggedReadouts xs (visible xs s) s
    (Step.run taggedStep xs s).1) a).val

private theorem liftPath {d c : Nat} {p : Option Bool} {xs ks : List Bool}
    (h : Path (edge d) p xs ks c) (s : Bank) :
    ∃ u : Trajectory taggedReadouts.Witness xs s (Step.run taggedStep xs s).1,
      u.outputs = (Step.run taggedStep xs s).2 ∧ tags u = ks := by
  induction h generalizing s with
  | nil => exact ⟨⟨⟨rfl⟩⟩,rfl,rfl⟩
  | @cons i p k a xs ks b e t ih =>
    obtain ⟨u,ho,ht⟩ := ih (taggedStep i s).1
    refine ⟨⟨_,_,taggedTick k i s,u⟩,?_,?_⟩
    · exact congrArg (List.cons (taggedStep i s).2) ho
    · exact congrArg (List.cons k) ht

/-- Every legal word lifts, including empty input. The inverse equivalence
preserves all occurrence tags and the prescribed endpoint and observations. -/
theorem reconstruct {d c : Nat} {p : Option Bool} {xs ks : List Bool}
    (h : Path (edge d) p xs ks c) (s : Bank) : ∃ a : Frame xs s, word a = ks := by
  obtain ⟨u,ho,ht⟩ := liftPath h s
  let e := Slice.expandedListEquiv taggedReadouts xs (visible xs s) s (Step.run taggedStep xs s).1
  let v := (⟨u,ho.trans (visible_eq xs s).symm⟩ :
    {t : Trajectory taggedReadouts.Witness xs s (Step.run taggedStep xs s).1 //
      t.outputs = List.ofFn (visible xs s)})
  refine ⟨e.symm v,?_⟩
  change tags (e (e.symm v)).val = ks
  rw [e.apply_symm_apply]
  exact ht

/-- Equality of the schedule and expanded optimum in excess units. The
universal bound on the right includes all licensed internal witnesses. -/
theorem expandedOpt (d : Nat) (p : Option Bool) (xs : List Bool) (s : Bank) (n : Nat) :
    Opt (edge d) p xs n ↔
    Best (fun v : Frame xs s × Nat => Path (edge d) p xs (word v.1) v.2) Prod.snd n := by
  constructor
  · rintro ⟨⟨ks,h⟩,lo⟩
    obtain ⟨a,rfl⟩ := reconstruct h s
    exact ⟨⟨(a,n),h,rfl⟩,fun v hv => lo _ _ hv⟩
  · rintro ⟨⟨⟨a,c⟩,h,rfl⟩,lo⟩
    refine ⟨⟨_,h⟩,?_⟩
    intro ks b g
    obtain ⟨v,rfl⟩ := reconstruct g s
    exact lo (v,b) g

/-- Copy the exact word from a different incoming runner. Only the first
fee can change. A blocked switch would invalidate this argument. -/
theorem copy {d c : Nat} {p : Option Bool} {xs ks : List Bool}
    (h : Path (edge d) p xs ks c) (q : Option Bool) :
    ∃ b, Path (edge d) q xs ks b ∧ b ≤ c + d := by
  cases h with
  | nil => exact ⟨0,.nil _,by omega⟩
  | @cons i p k a xs ks b e t =>
    refine ⟨fee d q k + miss k i + b,.cons rfl t,?_⟩
    unfold edge at e
    have : fee d q k ≤ d := by unfold fee; split <;> omega
    omega

/-- A request fixes the future inputs and hence every visible output and
the final bank. The prefix summary contains default and accumulated price. -/
def licensed (d : Nat) (s : Bank) (x : Option Bool × Nat) (xs : List Bool)
    (w : Σ ys, Frame ys s × Nat) : Prop :=
  w.1 = xs ∧ Path (edge d) x.1 w.1 (word w.2.1) w.2.2

/-- Whole price with the middle bank already recorded in the prefix. -/
def whole (s : Bank) (x : Option Bool × Nat) (xs : List Bool)
    (w : Σ ys, Frame ys s × Nat) := x.2 + (2 * xs.length + w.2.2)

/-- Prune at savings of at least d without changing even the chosen
suffix assignment. Use Replacement.prune with retained representatives. -/
theorem safe (d : Nat) (s : Bank) (x y : Option Bool × Nat) (h : x.2 + d ≤ y.2) :
    Covers (licensed d s) (whole s) x y := by
  apply bounded (licensed d s) (whole s) Prod.snd (fun _ xs w => 2 * xs.length + w.2.2)
    (fun _ _ _ _ => rfl) x y d h
  intro xs w hw
  obtain ⟨b,hb,le⟩ := copy hw.2 x.1
  exact ⟨⟨w.1,w.2.1,b⟩,⟨hw.1,hb⟩,by dsimp; omega⟩

/-- Glue actual histories at a common visible bank, preserving occurrence
choices. The first edge of the second history sees the last installed runner. -/
theorem glue {xs ys : List Bool} {s m t : Bank} {d a b : Nat} {p : Option Bool}
    (u : Trajectory taggedReadouts.Witness xs s m)
    (v : Trajectory taggedReadouts.Witness ys m t)
    (hu : Path (edge d) p xs (tags u) a)
    (hv : Path (edge d) (exitState p (tags u)) ys (tags v) b) :
    Path (edge d) p (xs ++ ys) (tags (u.append v)) (a+b) := by
  unfold tags
  rw [Slice.trajectoryFrames_append,List.map_append]
  exact join _ hu hv

/-- The exact uniform threshold for replacing copy by toggle. Below d the
request of d holds refutes coverage even allowing a different assignment. -/
theorem threshold (d a b : Nat) (s : Bank) :
    Covers (licensed d s) (whole s) (some true,a) (some false,b) ↔ a + d ≤ b := by
  refine ⟨?_,fun h => safe d s _ _ h⟩
  intro h
  obtain ⟨ks,g⟩ := (sharp d).2.1
  obtain ⟨w,rfl⟩ := reconstruct g s
  obtain ⟨⟨xs,v,c⟩,⟨he,hv⟩,le⟩ :=
    h (List.replicate d false) ⟨_,w,0⟩ ⟨rfl,g⟩
  dsimp at he
  subst xs
  have := (sharp d).1.2 _ c hv
  simp only [whole] at le
  omega

end Incidence.FeedbackControls.Switching
