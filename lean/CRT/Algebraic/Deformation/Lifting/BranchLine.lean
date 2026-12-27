module

public import CRT.Algebraic.Deformation.Lifting.BranchHilbert

/-!
# One incident pair supplies a uniform graded excess
Use all pure powers and every mixed monomial of a single coordinate line.
For m edges and degree d this counts m+d−1 restrictions.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Branch
open Matrix Module RegularShear
variable {t m k : ℕ}

open Graded
variable (G : Diagram t m)

/-- In degree 3+k one incident pair gives the line plus all remaining edge points. -/
theorem lineBound (e f : Fin m) (ne : e ≠ f) (h : Touch G e f) (k : ℕ) :
    m+(2+k) ≤ H (twice G).slices k := by
  let pure (i j : Fin m) := if j = i then 3+k else 0
  let mixed (i : Fin (2+k)) (j : Fin m) :=
    (if j = e then i.val+1 else 0) + (if j = f then 2+k-i.val else 0)
  let a := Sum.elim pure mixed
  have l (i : Fin (2+k)) : mixed i e = i.val+1 := by simp [mixed,ne]
  have d (i : Fin m) (j : Fin (2+k)) : pure i ≠ mixed j := by
    intro t
    have u := congrFun t e
    rw [l] at u
    unfold pure at u
    split at u <;> omega
  have inj : Function.Injective a := by
    rintro (i|i) (j|j) w
    · have u : pure i i = pure j i := congrFun w i
      by_cases t : i = j
      · rw [t]
      simp [pure,t] at u
    · exact (d i j w).elim
    · exact (d j i w.symm).elim
    have u : mixed i e = mixed j e := congrFun w e
    rw [l,l] at u
    exact congrArg Sum.inr (Fin.ext (by omega))
  have deg : ∀ i, ∑ j, a i j = 3+k := by
    rintro (i|i)
    · simp [a,pure]
    simp [a,mixed,Finset.sum_add_distrib]
    omega
  have s : ∀ i, Star G (fun j => a i j ≠ 0) := by
    rintro (i|i)
    · left
      intro j b u v
      have l : j = i := by by_contra t;simp [a,pure,t] at u
      have r : b = i := by by_contra t;simp [a,pure,t] at v
      rw [l,r]
    have w (j) (b : a (Sum.inr i) j ≠ 0) : j = e ∨ j = f := by
      by_contra! t
      simp [a,mixed,t.1,t.2] at b
    exact (starIff G _).mpr fun j b u v =>
      (starIff G _).mp ((flatIff G _).mp ((lineIff G e f).mpr h)) j b (w j u) (w b v)
  simpa using starBound G k a inj deg s

end Incidence.BilinearTensor.Branch
