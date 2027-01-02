module

public import CRT.Algebraic.Observation.CausalBlock

/-!
# Transfer across a causal boundary

Compare the two *stopped* mixed transcripts, then bill an arbitrary
resource on actual paths. A local upper tariff may charge selection
and decoding as well as the reads inside a block. Emit once at the end.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Fair
open Finset
open scoped Classical

variable {I J A S : Type} {d : ℕ} {x : S → I → Bool} {y : S → J → Bool}

/-- Additive price for a mixed log. Instantiations include physical calls,
coin count, and the weighted price of the executed instructions. -/
def charge (c : Option I → ℝ) (h : Record I) := (h.map fun e => c e.1).sum

namespace Adapter

variable (a : Adapter x y)

/-- Equality at the new stopping boundary forces the entire old transcript,
even if different physical states or different random tapes are compared. -/
theorem decode (P : Plan I A d) (s t : S) (u v : Tape d)
    (h : (a.lift P).log u (y s) = (a.lift P).log v (y t)) :
    P.log u (x s) = P.log v (x t) := by
  induction P with
  | stop => rfl
  | ask i l r hl hr =>
    simp only [lift,Block.splice_log] at h
    obtain ⟨e,_,k⟩ := (a.code i).parse _ _ _ _ h
    rw [a.correct,a.correct] at e
    cases b : x t i <;> simp [a.correct,e,b] at k
    · simp [Plan.log,e,b,hr _ _ k]
    · simp [Plan.log,e,b,hl _ _ k]
  | draw l r hl hr =>
    cases b : u 0 <;> cases c : v 0 <;> simp [lift,Plan.log,b,c] at h
    · simp [Plan.log,b,c,hr _ _ h]
    · simp [Plan.log,b,c,hl _ _ h]

/-- Exact expansion cost. A state-dependent local invoice charges each
invocation on this log. The coin step stays a single coin step. -/
def localFee (c : Option J → ℝ) (over : I → ℝ) (s : S) : Option I → ℝ
  | none => c none
  | some i => over i + charge c ((a.code i).word (y s))

/-- Reserve an upper fee per operation to get a composable hard budget.
Zero and unit tariffs let the same statement count individual resources. -/
theorem budget (P : Plan I A d) (c : Option J → ℝ) (over : I → ℝ)
    (cap : Option I → ℝ) (bound : ∀ s i, a.localFee c over s i ≤ cap i)
    (s : S) (u : Tape d) (emit : A → ℝ) :
    charge c ((a.lift P).log u (y s)) +
      charge (Option.elim · 0 over) (P.log u (x s)) + emit ((a.lift P).answer u (y s)) =
      charge (a.localFee c over s) (P.log u (x s)) + emit (P.answer u (x s)) ∧
    charge (a.localFee c over s) (P.log u (x s)) + emit (P.answer u (x s)) ≤
      charge cap (P.log u (x s)) + emit (P.answer u (x s)) := by
  rw [(a.run P s u).1,(a.run P s u).2]
  generalize P.log u (x s) = h
  constructor
  · apply congrArg (· + emit (P.answer u (x s)))
    induction h with
    | nil => simp [charge,expand]
    | cons e h ih =>
      rcases e with ⟨_|i,b⟩ <;>
        simp [charge,expand,localFee] at ih ⊢ <;> linarith
  · apply add_le_add_left
    induction h with
    | nil => exact le_rfl
    | cons e h ih =>
      simp only [charge,List.map_cons,List.sum_cons]
      exact add_le_add (bound s e.1) ih

/-- A pointwise comparison transfers a mean budget on the same law. -/
theorem expected [Fintype S] (μ : Law S) (f g : Tape d → S → ℝ)
    (h : ∀ u s, f u s ≤ g u s) :
    mean (fun u => μ.avg (f u)) ≤ mean (fun u => μ.avg (g u)) :=
  div_le_div_of_nonneg_right (sum_le_sum fun u _ =>
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h u s) (μ.pos s).le) (by positivity)

end Adapter

end Incidence.Transcript.Fair
