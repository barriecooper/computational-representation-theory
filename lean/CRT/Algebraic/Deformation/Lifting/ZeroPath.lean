module

public import CRT.Algebraic.Deformation.Lifting.NodeDecision

/-!
# Deterministic information along the zero path
The policy has exactly the earlier returned values. Replay uses induction on
the reading index. The recovery comparison needs restrictions only at zero.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open Matrix Polynomial
open scoped ComplexConjugate
variable {n : ℕ} {z : Fin n → ℂ} {H L δ : ℝ} {E : (Fin n → ℂ) → Prop}

/-- The jth query is a function of the preceding j readings. -/
abbrev Policy (n : ℕ) (α : Type) := (j : Fin n) → (Fin j.val → ℂ) → α

/-- Fixed list selected by a policy seeing only zeros. -/
def zeroPath {α : Type} (P : Policy n α) (j : Fin n) := P j 0

/-- Execute n queries with an arbitrary deterministic indexed response. -/
def transcript {α : Type} (P : Policy n α) (g : Fin n → α → ℂ) (j : Fin n) : ℂ :=
  g j (P j fun i => transcript P g ⟨i.val,by omega⟩)
termination_by j.val
decreasing_by exact i.isLt

/-- Every input consistent with zero readings at the zero path produces that transcript. -/
theorem replay {α : Type} (P : Policy n α) (g : Fin n → α → ℂ)
    (h : ∀ j, g j (zeroPath P j) = 0) : transcript P g = 0 := by
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [transcript]
    have e : (fun i : Fin j.val => transcript P g ⟨i.val,by omega⟩) = 0 := by
      funext i
      exact ih _ (show (⟨i.val,by omega⟩ : Fin n) < j from i.isLt)
    rw [e]
    exact h j

/-- Fixed polynomial and indexed noise, with no factor access. -/
def adaptiveRisk (P : Policy n ℂ) (H : ℝ) (E : (Fin n → ℂ) → Prop)
    (F : (Fin n → ℂ) → Fin n → ℂ) (L : ℝ) :=
  ∀ p : ℂ[X], Allowed n H p → ∀ e, E e → ∀ k : Fin n,
    ‖F (transcript P (fun j x => p.eval x + e j)) k - p.coeff k.val‖ ≤ L

/-- Extract a fixed design with the same guarantee. The decoder may change. -/
theorem freeze (hn : 2 ≤ n) (hp : 0 ≤ H) (zero : E 0)
    (sym : ∀ e, E e → E (-e)) {P : Policy n ℂ} {F}
    (f : adaptiveRisk P H E F L) : Possible (zeroPath P) H E L := by
  let z := zeroPath P
  have test : Invisible (nodeMatrix z) (high z) (Box H) E L := by
    intro x h a e b w k
    obtain ⟨p,m,u,v⟩ := realise hn hp x h a
    have r (j) : p.eval (zeroPath P j) + e j = 0 := by
      rw [splitEval hn p m.1]
      simp_rw [u,v]
      exact congrFun w j
    apply opposite _ (F 0 k)
    · have t := f p m e b k
      rwa [replay P _ r,u] at t
    have t := f (-p) (by simpa [Allowed] using m) (-e) (sym e b) k
    have q (j) : (-p).eval (zeroPath P j) + (-e) j = 0 := by
      rw [eval_neg,Pi.neg_apply,← neg_add,r,neg_zero]
    rwa [replay P _ q,coeff_neg,u] at t
  have hv := necessaryUnit test (fun _ => by simpa using hp) zero
  exact ⟨_,(bridge hn hp).mpr (inverseRisk hv test)⟩

/-- Policies with admissible zero paths achieve exactly the fixed-list possibilities
for any list constraint. Constant policies supply the converse. -/
theorem policyDecision (hn : 2 ≤ n) (hp : 0 ≤ H) (zero : E 0)
    (sym : ∀ e, E e → E (-e)) (C : (Fin n → ℂ) → Prop) :
    (∃ P F, C (zeroPath P) ∧ adaptiveRisk P H E F L) ↔
      ∃ z, C z ∧ Possible z H E L := by
  constructor
  · rintro ⟨P,F,a,f⟩
    exact ⟨_,a,freeze hn hp zero sym f⟩
  rintro ⟨z,a,F,f⟩
  refine ⟨fun j _ => z j,F,a,?_⟩
  intro p m e b k
  have t : transcript (fun j _ => z j) (fun j x => p.eval x + e j) =
      fun j => p.eval (z j) + e j := by
    funext j
    rw [transcript]
  rw [t]
  exact f p m e b k

end Incidence.BilinearTensor.Noisy
