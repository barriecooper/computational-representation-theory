module

public import CRT.Algebraic.Observation.CausalCharge

/-!
# History-dependent permission to run a block

The policy can only use the ordered prefix. Check each replacement
at that prefix, including permissions for all its internal operations.
`Adapter.permitted` composes these checks through a stopping boundary.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Fair
open Finset
open scoped Classical

variable {I J A S : Type} {d : ℕ} {x : S → I → Bool} {y : S → J → Bool}

/-- Validity of a sequence from an already attained log. A permission
test sees the instruction before the reply. -/
def Allowed (may : Record I → Option I → Prop) : Record I → Record I → Prop
  | _, [] => True
  | h, e :: es => may h e.1 ∧ Allowed may (h ++ [e]) es

/-- Sequence two authorised traces without forgetting the first. -/
theorem Allowed.join {p : Record I → Option I → Prop} {h l r : Record I}
    (first : Allowed p h l) (second : Allowed p (h ++ l) r) :
    Allowed p h (l ++ r) := by
  induction l generalizing h with
  | nil => simpa using second
  | cons e l ih =>
    rw [Allowed] at first
    exact ⟨first.1,ih first.2 (by simpa using second)⟩

/-- A local simulation only has to check one decoded instruction at a time.
The new permission can constrain the internal path of a protocol too. -/
theorem Adapter.permitted (a : Adapter x y) (p : Record I → Option I → Prop)
    (q : Record J → Option J → Prop) (s : S)
    (step : ∀ h (e : Option I × Bool), p h e.1 → Allowed q (a.expand s h) (a.expand s [e]))
    (P : Plan I A d) (u : Tape d) (legal : Allowed p [] (P.log u (x s))) :
    Allowed q [] ((a.lift P).log u (y s)) := by
  rw [(a.run P s u).1]
  suffices ∀ h l, Allowed p h l → Allowed q (a.expand s h) (a.expand s l) from
    this _ _ legal
  intro h l
  induction l generalizing h with
  | nil => exact fun _ => trivial
  | cons e l ih =>
    intro ok
    rw [Allowed] at ok
    have l1 := step h e ok.1
    have l2 := ih (h ++ [e]) ok.2
    have l3 := l1.join (r := a.expand s l) (by simpa [expand] using l2)
    simpa [expand] using l3

end Incidence.Transcript.Fair
