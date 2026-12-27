module

public import CRT.Representations.Feedback.SelectTree

/-!
# Stability of deterministic tree selection
Preserving strict comparisons in both directions preserves ties too.
This concerns traversal selection, not feasibility of old row witnesses.
-/

@[expose] public section
namespace Incidence.Prim
open Join

variable {I : Type} [DecidableEq I] (ids : List I) (w v : I × I → Value)

/-- All cut choices and their tie breaks survive order-preserving changes. -/
theorem stable (h : ∀ p q, key (w p) < key (w q) ↔ key (v p) < key (v q))
    (k : ℕ) (J : Finset I) (s : Shape I) :
    grow ids w k J s = grow ids v k J s := by
  have eq (U : Finset I) : pick ids w U = pick ids v U := by
    have le (p q) : key (w p) ≤ key (w q) ↔ key (v p) ≤ key (v q) := by
      rw [← not_lt,← not_lt,h]
    apply Option.ext
    intro p
    simp only [pick,List.argmax_eq_some_iff,Function.comp_def,le]
  induction k generalizing J s with
  | zero => rfl
  | succ k ih =>
    rw [grow,grow,eq]
    cases pick ids v J with
    | none => rfl
    | some p => exact ih _ _

/-- Tariffs and tests do not affect the chosen shape when lengths agree. -/
theorem reuse [Fintype I] {T L O C A B : Type} [DecidableEq T] [Fintype T]
    [Fintype L] (Q : ChargedRunner T L O C) (r : I → T) (a : Input I A) (b : Input I B)
    (h : ∀ i, (a.rows i).length = (b.rows i).length) :
    select Q r ids a = select Q r ids b := by
  have e : values (regions Q r ids).1 a = values (regions Q r ids).1 b := by
    funext p
    simp only [values,h]
  unfold select
  simp only [e]

end Incidence.Prim
