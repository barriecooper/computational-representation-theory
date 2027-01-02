module

public import CRT.Algebraic.Observation.FairTape

/-!
# What does a requested bit reveal?

Test a concrete ordered prefix of the operational log. Even if earlier
questions decide whether to draw at all, extending this cell by either
coin outcome halves each state weight. The posterior therefore stays put.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Fair
open Finset


variable {I A S : Type} {d : ℕ}

namespace Plan

/-- A prefix whose next instruction is a draw. The constructors follow
the addresses and outcomes in order, without inspecting the unused tape. -/
inductive Before : {d : ℕ} → Plan I A d → List (Option I × Bool) → Prop
  /-- A fresh request now. -/
  | now {d : ℕ} {l r : Plan I A d} : Before (.draw l r) []
  /-- Enter the child selected by a paid answer. -/
  | query {d : ℕ} {l r : Plan I A d} {i : I} {b : Bool} {h} : Before (if b then l else r) h →
      Before (.ask i l r) ((some i,b) :: h)
  /-- Enter the child selected by an earlier coin. -/
  | toss {d : ℕ} {l r : Plan I A d} {b : Bool} {h} : Before (if b then l else r) h →
      Before (.draw l r) ((none,b) :: h)

open Classical in
/-- Probability of an observed prefix on fixed physical data. -/
def reach (P : Plan I A d) (x : I → Bool) (h : List (Option I × Bool)) :=
  mean fun u => if h <+: P.log u x then 1 else 0

private theorem queryStep (i : I) (l r : Plan I A d) (b : Bool)
    (x : I → Bool) (h : List (Option I × Bool)) :
    (ask i l r).reach x ((some i,b)::h) =
      if x i = b then (if b then l else r).reach x h else 0 := by
  classical
  cases e : x i <;> cases b <;> simp [reach,log,e,flat]

private theorem coinStep (l r : Plan I A d) (b : Bool)
    (x : I → Bool) (h : List (Option I × Bool)) :
    (draw l r).reach x ((none,b)::h) = (if b then l else r).reach x h / 2 := by
  classical
  unfold reach
  rw [fork]
  cases b <;> simp [log,pushBit,flat]

/-- Actual ordered cell splitting. A stopped branch cannot create an extra bit. -/
theorem halves {P : Plan I A d} {h : List (Option I × Bool)}
    (g : Before P h) (x : I → Bool) (b : Bool) :
    P.reach x (h ++ [(none,b)]) = P.reach x h / 2 := by
  induction g with
  | now => rw [List.nil_append,coinStep]; simp [reach,flat]
  | query _ ih => rw [List.cons_append,queryStep,queryStep,ih]; split <;> simp
  | toss _ ih => rw [List.cons_append,coinStep,coinStep,ih]

/-- Conditional mean on a prefix cell. A null cell has the zero convention. -/
def posterior [Fintype S] (μ : Law S) (o : S → I → Bool) (f : S → ℝ)
    (P : Plan I A d) (h : List (Option I × Bool)) :=
  (∑ s, μ.mass s * P.reach (o s) h * f s) / ∑ s, μ.mass s * P.reach (o s) h

/-- A fresh coin has zero immediate innovation for any physical state target. -/
theorem unchanged [Fintype S] (μ : Law S) (o : S → I → Bool) (f : S → ℝ)
    {P : Plan I A d} {h : List (Option I × Bool)} (g : Before P h) (b : Bool) :
    posterior μ o f P (h ++ [(none,b)]) = posterior μ o f P h := by
  simp only [posterior,halves g,← mul_div_assoc]
  exact innovation (fun s => μ.mass s * P.reach (o s) h) f

end Plan
end Incidence.Transcript.Fair
