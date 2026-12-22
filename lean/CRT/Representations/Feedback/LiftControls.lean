module

public import CRT.Representations.Feedback.Retained
public import CRT.Representations.Feedback.OwnerCost
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Hidden phase, occurrence tags and a merging fork

Try `phasePrice` for a one-residual cycle of arbitrary positive length.
`flipObstruction` changes the actual occurrence of a copy assignment,
whereas `keepSection` preserves it. The last test uses two distinct
letters reaching a terminal state, so loop checks alone are insufficient.
All transitions below are stipulated concrete operations, not resets.
-/

@[expose] public section
noncomputable section

namespace Incidence.LiftControls

open ChargedRunner OwnerCost Finset
open scoped Fin.NatCast

/-- A single visible state with one enabled action of unit price. -/
def point : ChargedRunner Unit Unit Unit ℕ := ⟨id,fun _ _ => some (1,())⟩

/-- One operation rotates through all n positive hidden phases. -/
def phase (n : ℕ) [NeZero n] : ChargedRunner (Fin n) Unit Unit ℕ :=
  ⟨fun _ => (),fun i _ => some (1,i+1)⟩

variable (n : ℕ) [NeZero n]

/-- Forgetting phase preserves all observations, fees and steps. -/
theorem collapse : (phase n).Hom point (fun _ => ()) :=
  ⟨fun _ => rfl,fun _ _ => rfl⟩

/-- The canonical residual is unique and inhabited. -/
theorem oneResidual : ∃ r, ∀ i, (phase n).code i = r := by
  refine ⟨(phase n).code 0,fun i => Subtype.ext ?_⟩
  exact ((collapse n).view_eq i).trans ((collapse n).view_eq 0).symm

/-- Every retained family must store all phases. This lower bound is for
the fixed rotation with no operation allowing representative replacement. -/
theorem phasePrice : (phase n).Minimum (phase n).code (fun _ => True) n := by
  constructor
  · exact ⟨univ,⟨fun _ _ => trivial,fun y => by
      obtain ⟨i,rfl⟩ := (phase n).onto y
      exact ⟨i,mem_univ _,rfl⟩,fun _ _ _ _ _ _ => mem_univ _⟩,by simp⟩
  intro A g
  obtain ⟨i,hi,_⟩ := g.2.1 ((phase n).code 0)
  have all (j : ℕ) : i + (j : Fin n) ∈ A := by
    induction j with
    | zero => simpa using hi
    | succ j ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact g.2.2 _ ih () 1 _ rfl
  have eq : A = univ := by
    ext y
    have t := all (y-i).val
    simpa using t
  simp [eq]

/-- At one phase the forced state works for every residual. -/
theorem singletonPhase : ∃ s, (phase 1).Section point (fun _ => ()) (fun _ => True) s := by
  refine ⟨fun _ => 0,section_of_edges (collapse 1) (fun _ => rfl) (fun _ => trivial) ?_⟩
  intro y a c z e
  simp [point] at e
  simp [phase,e]

/-- The actual one-site incidence witness, with a unit word and a Boolean tag. -/
abbrev Witness := Assignment (network (id : Unit → Unit)) (words Unit)

/-- Read the hidden occurrence component of the supplied assignment. -/
def tag (x : Witness) : Bool := (x.occurrence () ()).2

/-- Keep the recurrence solution and update its tag function pointwise.
The inverse recurrence constructs a full assignment with both port equations. -/
def update (op : Bool → Bool) (x : Witness) : Witness :=
  let e := recurrence (id : Unit → Unit) Unit
  e.symm ((e x).1,op ∘ (e x).2)

/-- Updating does not replace the vertex values. -/
theorem preserves (op : Bool → Bool) (x : Witness) :
    (update op x).vertex () = x.vertex () := rfl

/-- The occurrence actually undergoes the specified operation. -/
theorem changes (op : Bool → Bool) (x : Witness) :
    tag (update op x) = op (tag x) := rfl

/-- The licensed update costs one for both operations. -/
def gate (op : Bool → Bool) : ChargedRunner Witness Unit Unit ℕ :=
  ⟨fun x => x.vertex () (),fun x _ => some (1,update op x)⟩

/-- Both policies realise the same one-state machine on all words. -/
theorem gateHom (op : Bool → Bool) : (gate op).Hom point (fun _ => ()) :=
  ⟨fun _ => rfl,fun _ _ => rfl⟩

/-- All supplied assignments have one residual, even across policies. -/
theorem sameGate (op q : Bool → Bool) (x y : Witness) :
    (gate op).Same (gate q) x y :=
  ((gateHom op).view_eq x).trans ((gateHom q).view_eq y).symm

/-- Every possible root lift flips. Even the canonical code has no
coherent inverse under this operation, despite unrestricted eligibility. -/
theorem flipObstruction :
    ¬ ∃ s, (gate Bool.not).Section (gate Bool.not).core (gate Bool.not).code
      (fun _ => True) s := by
  rintro ⟨s,g⟩
  let P := gate Bool.not
  let a : Witness := realize id (fun _ : Unit => ()) (fun _ => rfl) (fun _ => false)
  let x := s (P.code a)
  have pin : s (P.code x) = x := congrArg s (g.1 _)
  have r : update Bool.not x ∈ P.orbit x :=
    extend (self x) (a := ()) (c := 1) rfl
  have e : P.code (update Bool.not x) = P.code x := Subtype.ext (sameGate _ _ _ _)
  have t := g.forced pin r
  rw [e,pin] at t
  have ne := congrArg tag t
  rw [changes] at ne
  cases htag : tag x <;> simp [htag] at ne

/-- Keeping the occurrence unchanged permits a constant section on the
same external machine. It need not recover a supplied opposite tag. -/
theorem keepSection : ∃ s, (gate id).Section point (fun _ => ()) (fun _ => True) s := by
  let a : Witness := realize id (fun _ : Unit => ()) (fun _ => rfl) (fun _ => false)
  refine ⟨fun _ => a,section_of_edges (gateHom id) (fun _ => rfl) (fun _ => trivial) ?_⟩
  intro y u c z e
  have h : c = 1 := (congrArg Prod.fst (Option.some.inj e)).symm
  rw [h]
  rfl

/-- The visible fork has distinct initial and terminal observations.
Both letters lead directly to the terminal, which rejects every letter. -/
def fork : ChargedRunner Bool Bool Bool ℕ :=
  ⟨id,fun t a => if t then none else some (if a then 2 else 1,true)⟩

/-- Each incoming edge writes its letter into hidden storage. -/
def merge : ChargedRunner (Bool × Bool) Bool Bool ℕ :=
  ⟨Prod.fst,fun x a => if x.1 then none else some (if a then 2 else 1,(true,a))⟩

/-- Forgetting the written bit projects exactly, including terminal rejection. -/
theorem mergeHom : merge.Hom fork Prod.fst := by
  refine ⟨fun _ => rfl,?_⟩
  rintro ⟨t,b⟩ a
  cases t <;> rfl

/-- The empty observation distinguishes the two visible states. -/
theorem separated : Function.Injective fork.code := by
  intro x y e
  have g := congrFun (congrArg Subtype.val e) []
  simpa [ChargedRunner.code,view,fork] using g

/-- No initial bit repairs the rejoining paths, even with different fees. -/
theorem noFork : ¬ ∃ s, merge.Section fork Prod.fst (fun _ => True) s := by
  rintro ⟨s,g⟩
  have eq (a : Bool) : (s true).2 = a := by
    have t := g.2.2.2 false a
    have e : (s false).1 = false := g.1 _
    simp [merge,fork,e] at t
    exact (congrArg Prod.snd t).symm
  exact Bool.noConfusion ((eq false).symm.trans (eq true))

end Incidence.LiftControls
