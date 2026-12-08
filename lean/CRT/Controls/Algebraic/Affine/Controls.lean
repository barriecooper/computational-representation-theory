module

public import CRT.Algebraic.Affine.Incidence
meta import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

@[expose] public section

namespace Incidence.AffineGraph.Controls

def edge : Graph (Bool ⊕ Empty) Unit where
  source _ := .inl false
  target _ := .inl true

def edgeSolution (b s : F₂) : edge.Solution (fun _ => b) :=
  ⟨Sum.elim (fun v => if v then s + b else s) Empty.elim, by
    funext e
    change s + b - s = b
    exact add_sub_cancel_left s b⟩

def parallelParity (b : C1 (Unit ⊕ Unit)) : F₂ :=
  b (.inl ()) - b (.inr ())

theorem parallelParity_delta (z : C0 (JoinedVertex Bool Empty Empty)) :
    parallelParity ((join edge edge).delta z) = 0 := by
  change (z (.inl true) - z (.inl false)) - (z (.inl true) - z (.inl false)) = 0
  exact sub_self _

def parallelCheck (a b : F₂) : Bool := decide (a = b)

theorem parallelCheck_correct (a b : F₂) :
    parallelCheck a b = true ↔
      obstruction edge edge (edgeSolution a 0) (edgeSolution b 0) = 0 := by
  rw [parallelCheck, decide_eq_true_eq, obstruction_zero_iff_global, Graph.class_eq_zero_iff]
  constructor
  · intro h
    subst b
    let x := edgeSolution a 0
    exact ⟨(joinSolutionEquiv edge edge _ _).symm ⟨(x, x), funext fun _ => sub_self _⟩⟩
  · rintro ⟨z⟩
    have h := parallelParity_delta z.val
    rw [z.property] at h
    exact sub_eq_zero.mp h

/-- A path with two directed edges, sharing only its endpoints with the other piece. -/
def path : Graph (Bool ⊕ Unit) Bool where
  source e := if e then .inr () else .inl false
  target e := if e then .inl true else .inr ()

def pathParity (b : C1 Bool) : F₂ := b false + b true

def pathSolution (b : C1 Bool) (s : F₂) : path.Solution b :=
  ⟨Sum.elim (fun v => if v then s + pathParity b else s) (fun _ => s + b false), by
    funext e
    cases e
    · change s + b false - s = b false
      abel
    · change s + (b false + b true) - (s + b false) = b true
      abel⟩

theorem pathParity_delta (x : C0 (Bool ⊕ Unit)) :
    pathParity (path.delta x) = x (.inl true) - x (.inl false) := by
  change (x (.inr ()) - x (.inl false)) + (x (.inl true) - x (.inr ())) = _
  abel

def pathCheck (b c : C1 Bool) : Bool := decide (pathParity b = pathParity c)

theorem pathCheck_correct (b c : C1 Bool) :
    pathCheck b c = true ↔
      obstruction path path (pathSolution b 0) (pathSolution c 0) = 0 := by
  rw [pathCheck, decide_eq_true_eq, obstruction_zero_iff_compatible]
  constructor
  · intro h
    refine ⟨⟨(pathSolution b 0, pathSolution c 0), ?_⟩⟩
    funext i
    cases i
    · exact sub_self 0
    · change (0 + pathParity b) - (0 + pathParity c) = 0
      rw [h, sub_self]
  · rintro ⟨⟨⟨x, y⟩, h⟩⟩
    rw [← x.property, ← y.property, pathParity_delta, pathParity_delta]
    have ht : x.val (.inl true) = y.val (.inl true) := sub_eq_zero.mp (congrFun h true)
    have hf : x.val (.inl false) = y.val (.inl false) := sub_eq_zero.mp (congrFun h false)
    rw [ht, hf]

theorem constantShift_adjusts :
    mismatch (edgeSolution 0 1).val (edgeSolution 0 0).val ≠ 0 ∧
      obstruction edge edge (edgeSolution 0 1) (edgeSolution 0 0) = 0 := by
  constructor
  · intro h
    have hh := congrFun h false
    change (1 : F₂) - 0 = 0 at hh
    exact one_ne_zero (by simpa only [sub_zero] using hh)
  · rw [obstruction_independent edge edge (edgeSolution 0 1) (edgeSolution 0 0)
      (edgeSolution 0 0) (edgeSolution 0 0)]
    exact (parallelCheck_correct 0 0).mp (by decide)

def controlResults : List Bool :=
  [parallelCheck 0 1, parallelCheck 0 0,
    pathCheck (fun _ => 0) (fun e => if e then 1 else 0),
    pathCheck (fun _ => 0) (fun _ => 1)]

#guard controlResults == [false, true, false, true]
#eval controlResults

#print axioms parallelCheck_correct
#print axioms pathCheck_correct
#print axioms constantShift_adjusts

end Incidence.AffineGraph.Controls
