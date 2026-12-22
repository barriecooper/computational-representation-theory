module

public import CRT.Representations.Feedback.SafetyMap
meta import CRT.Representations.Feedback.SafetyMap
meta import CRT.Representations.Feedback.Safety
meta import Mathlib.Data.Finset.Card

/-!
# When forgetting an installation creates a spurious win

Compare `full` with the existential image `visible`. The repaired
projection keeps the two active commitments apart while merging the
released states. Labels in the summaries hide the occurrence tag.
-/

@[expose] public section
namespace Incidence.FeedbackControls.Monitor
open Safety

/-- Reachable monitor states. P follows one hold, Z and T are the
constant tails, X is released. The two digits are default and misses. -/
inductive State where
  | start | p00 | p11 | z00 | t01 | t11 | x00 | x10
  deriving DecidableEq, Repr
open State

/-- Explicit list for both the solver and the existential image. -/
def nodes := [start,p00,p11,z00,t01,t11,x00,x10]

/-- Append the installed tag and the next monitor state, omitting
switches and second misses on a still compatible prefix. -/
def row : State → Bool → List (Bool × State)
  | start,false => [(false,p00),(true,p11)]
  | start,true => [(false,x00),(true,x10)]
  | p00,false => [(false,z00)]
  | p00,true => [(false,t01)]
  | p11,false => []
  | p11,true => [(true,t11)]
  | z00,false => [(false,z00)]
  | z00,true => [(false,x00)]
  | t01,false => [(false,x00)]
  | t01,true => []
  | t11,false => [(true,x10)]
  | t11,true => [(true,t11)]
  | x00,_ => [(false,x00)]
  | x10,_ => [(true,x10)]

/-- Complete game before restoring the independent visible bank. -/
def full : Safety State Bool Bool where
  states := nodes.toFinset
  inputs := [false,true]
  covers s := by cases s <;> decide
  reads i := by cases i <;> decide
  row := row

/-- Exact reachable paths, including the empty execution. -/
inductive Reaches : State → Prop where
  | root : Reaches start
  | move {s t d i} : Reaches s → (d,t) ∈ row s i → Reaches t

/-- Every state used to construct the summary actually occurs. -/
theorem reachable (s : State) : Reaches s := by
  have a := Reaches.move (i := false) (d := false) (t := p00) .root (by decide)
  have b := Reaches.move (i := false) (d := true) (t := p11) .root (by decide)
  cases s
  · exact .root
  · exact a
  · exact b
  · exact .move (i := false) (d := false) a (by decide)
  · exact .move (i := true) (d := false) a (by decide)
  · exact .move (i := true) (d := true) b (by decide)
  · exact .move (i := true) (d := false) .root (by decide)
  · exact .move (i := true) (d := true) .root (by decide)

/-- Visible actions omit the default. The input and bank determine the output. -/
def hide (_ : Bool) := ()

variable {T : Type} [DecidableEq T]

/-- Compute the union of the concrete rows over each fibre. -/
def summary (q : State → T) (onto : Function.Surjective q) : Safety T Bool Unit where
  states := (nodes.map q).toFinset
  inputs := [false,true]
  covers t := by
    obtain ⟨s,rfl⟩ := onto t
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨s,by cases s <;> decide,rfl⟩)
  reads i := by cases i <;> decide
  row t i := (nodes.filter fun s => decide (q s = t)).flatMap fun s =>
    (row s i).map (project q hide)

/-- The computed summary includes precisely the projected responses. -/
theorem image (q : State → T) (onto : Function.Surjective q) :
    Image full (summary q onto) q hide := by
  intro t i r
  have h (s : State) : s ∈ nodes := by cases s <;> decide
  simp only [summary,List.mem_flatMap,List.mem_filter,decide_eq_true_eq,h,true_and,
    List.mem_map,full]

/-- Forget the installed bit while retaining phase and active miss count. -/
inductive View where
  | root | p0 | p1 | z | t | x
  deriving DecidableEq, Repr

/-- The only ambiguous fibres are the two T and the two X states. -/
def erase : State → View
  | start => .root
  | p00 => .p0
  | p11 => .p1
  | z00 => .z
  | t01 | t11 => .t
  | x00 | x10 => .x

/-- Every visible state has a reachable representative. -/
theorem erase_onto : Function.Surjective erase := by
  intro v
  cases v
  · exact ⟨start,rfl⟩
  · exact ⟨p00,rfl⟩
  · exact ⟨p11,rfl⟩
  · exact ⟨z00,rfl⟩
  · exact ⟨t01,rfl⟩
  · exact ⟨x00,rfl⟩

/-- Existential image after forgetting the commitment. -/
def visible := summary erase erase_onto

/-- The true loop borrowed from T11 is impossible at T01. -/
theorem false_switch :
    (false,t01) ∈ row p00 true ∧ (true,t11) ∈ row p11 true ∧
    erase t01 = erase t11 ∧ ((),erase t11) ∈ visible.row (erase t01) true ∧
    row t01 true = [] := by decide

/-- A reachable failure of the lifting square. -/
theorem broken : ¬ Back full visible erase hide := by
  intro h
  obtain ⟨r,a,_⟩ := h t01 true _ false_switch.2.2.2.1
  exact List.not_mem_nil a

/-- Retain the commitment only where needed to resolve the active tail. -/
inductive Block where
  | root | p0 | p1 | z | left | right | x
  deriving DecidableEq, Repr

/-- Merge only the two released states. -/
def keep : State → Block
  | start => .root
  | p00 => .p0
  | p11 => .p1
  | z00 => .z
  | t01 => .left
  | t11 => .right
  | x00 | x10 => .x

/-- All repaired blocks are inhabited. -/
theorem keep_onto : Function.Surjective keep := by
  intro t
  cases t
  · exact ⟨start,rfl⟩
  · exact ⟨p00,rfl⟩
  · exact ⟨p11,rfl⟩
  · exact ⟨z00,rfl⟩
  · exact ⟨t01,rfl⟩
  · exact ⟨t11,rfl⟩
  · exact ⟨x00,rfl⟩

/-- Positive transport control with a genuinely nontrivial fibre. -/
def repaired := summary keep keep_onto

/-- Only the two released representatives need comparing. -/
theorem repaired_back : Back full repaired keep hide := by
  apply (repair _ _ _ _ (image keep keep_onto)).mpr
  intro s t h i r e
  by_cases g : s = t
  · subst t; exact ⟨r,e,rfl⟩
  cases s <;> cases t <;> simp [keep] at h g
  · simp [full,row] at e
    subst r
    exact ⟨(false,x00),by cases i <;> decide,rfl⟩
  · simp [full,row] at e
    subst r
    exact ⟨(true,x10),by cases i <;> decide,rfl⟩

omit [DecidableEq T] in
/-- Any strong repair must distinguish these two active representatives. -/
theorem necessary_split (q : State → T) (h : Uniform full q hide) : q t01 ≠ q t11 := by
  intro e
  obtain ⟨_,a,_⟩ := h t01 t11 e true (true,t11) (by decide)
  exact List.not_mem_nil a

/-- The repaired quotient has the largest possible blocks among
refinements of the visible partition satisfying full lifting. -/
theorem coarsest {U : Type} (q : State → U) (h : Uniform full q hide)
    (refines : ∀ a b, q a = q b → erase a = erase b)
    (a b : State) (e : q a = q b) : keep a = keep b := by
  have v := refines _ _ e
  cases a <;> cases b <;> first | rfl | contradiction | exact (necessary_split q h e).elim |
    exact (necessary_split q h e.symm).elim

/-- Survivor cardinalities through the first stationary round. -/
theorem counts :
    [0,1,2,3,4].map (fun n => (full.live n).card) = [8,6,5,4,4] ∧
    [0,1,2].map (fun n => (visible.live n).card) = [6,5,5] := by decide

/-- The chosen abstract response at the root enters the spurious branch. -/
theorem root :
    full.counter start = some (3,false) ∧ start ∉ full.win ∧
    View.root ∈ visible.win ∧ visible.pick visible.win .root false = some ((),.p0) := by
  decide

/-- Both directions of strong transport apply at every depth. -/
theorem repaired_exact (s : State) (n : ℕ) :
    keep s ∈ repaired.live n ↔ s ∈ full.live n :=
  ⟨reflect_live full repaired keep hide repaired_back n s,
    forward full repaired keep hide (image_forward _ _ _ _ (image keep keep_onto)) n s⟩

#eval [0,1,2,3,4].map fun n => (full.live n).card
#eval [0,1,2].map fun n => (visible.live n).card
#eval nodes.map fun s => (s,full.counter s,full.pick full.win s true)
#eval visible.pick visible.win .root false
#eval resolve full keep hide x10 false ((),Block.x)

end Incidence.FeedbackControls.Monitor
