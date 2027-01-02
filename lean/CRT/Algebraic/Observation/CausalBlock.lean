module

public import CRT.Algebraic.Observation.MixedCell

/-!
# Refining one paid instruction

A block is deterministic between shared draws. It may branch and ask
again before returning the decoded bit. The two continuations resume
with all unspent tape. Read `parse` for the causal boundary property and
`splice_log` for the link to the mixed operational semantics.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Fair
open Finset
open scoped Classical

variable {I J A S : Type} {d : ℕ}

/-- The actual mixed record, including repetitions and paid coin outcomes. -/
abbrev Record (J : Type) := List (Option J × Bool)

/-- A finite adaptive subroutine, with no access to the random tape. -/
inductive Block (J : Type)
  /-- Return the bit computed so far. -/
  | ret (b : Bool)
  /-- Select a physical query, then use its answer. -/
  | get (j : J) (yes no : Block J)

namespace Block

/-- The local decoder follows only the observed path. -/
def bit : Block J → (J → Bool) → Bool
  | .ret b, _ => b
  | .get j l r, y => if y j then l.bit y else r.bit y

/-- No draw is consumed while computing this word. -/
def word : Block J → (J → Bool) → Record J
  | .ret _, _ => []
  | .get j l r, y => (some j,y j) :: (if y j then l.word y else r.word y)

/-- Even with arbitrary tails, two parses of the same prefix agree on
the response and the boundary. A return consumes no future event. -/
theorem parse (B : Block J) (x y : J → Bool) (u v : Record J)
    (h : B.word x ++ u = B.word y ++ v) :
    B.bit x = B.bit y ∧ B.word x = B.word y ∧ u = v := by
  induction B with
  | ret => exact ⟨rfl,rfl,h⟩
  | get j l r hl hr =>
    cases e : x j <;> cases f : y j <;> simp [word,e,f] at h
    · simpa [word,bit,e,f] using hr h
    · simpa [word,bit,e,f] using hl h

/-- Inline the code at a branch of a mixed reader. -/
def splice (a b : Plan J A d) : Block J → Plan J A d
  | .ret c => if c then a else b
  | .get j l r => .ask j (splice a b l) (splice a b r)

/-- The realised block is an initial segment, with exactly the appropriate
continuation on the untouched tape. -/
theorem splice_log (B : Block J) (a b : Plan J A d) (u : Tape d) (y : J → Bool) :
    (B.splice a b).log u y = B.word y ++ (if B.bit y then a.log u y else b.log u y) := by
  induction B with
  | ret c => cases c <;> rfl
  | get j l r hl hr => cases e : y j <;> simp [splice,Plan.log,word,bit,e,hl,hr]

/-- The surrounding program sees just the returned response. -/
theorem splice_answer (B : Block J) (a b : Plan J A d) (u : Tape d) (y : J → Bool) :
    (B.splice a b).answer u y = if B.bit y then a.answer u y else b.answer u y := by
  induction B with
  | ret c => cases c <;> rfl
  | get j l r hl hr => cases e : y j <;> simp [splice,Plan.answer,bit,e,hl,hr]

end Block

/-- Each operation must be correct on physical states. Local protocols
can carry extra observations not returned to the coarse continuation. -/
structure Adapter (x : S → I → Bool) (y : S → J → Bool) where
  /-- One adaptive finite implementation per operation. -/
  code : I → Block J
  /-- Local reply agreement, with no premise about terminal risks. -/
  correct : ∀ i s, (code i).bit (y s) = x s i

namespace Adapter

variable {x : S → I → Bool} {y : S → J → Bool} (a : Adapter x y)

/-- Reuse the same fresh draw at each coin instruction. -/
def lift : {d : ℕ} → Plan I A d → Plan J A d
  | _, .stop z => .stop z
  | _, .ask i l r => (a.code i).splice (lift l) (lift r)
  | _, .draw l r => .draw (lift l) (lift r)

/-- Expand a decoded prefix at the current state. Concatenation preserves
all earlier responses, including repeated questions. -/
def expand (s : S) (h : Record I) : Record J :=
  h.flatMap fun e => match e.1 with
    | none => [(none,e.2)]
    | some i => (a.code i).word (y s)

/-- Stopping, including early stopping, commutes with execution. -/
theorem run (P : Plan I A d) (s : S) (u : Tape d) :
    (a.lift P).log u (y s) = a.expand s (P.log u (x s)) ∧
    (a.lift P).answer u (y s) = P.answer u (x s) := by
  induction P with
  | stop => exact ⟨rfl,rfl⟩
  | ask i l r hl hr =>
    cases h : x s i <;>
      simp [lift,Block.splice_log,Block.splice_answer,a.correct,Plan.log,Plan.answer,h,
        (hl u).1,(hl u).2,(hr u).1,(hr u).2,expand]
  | draw l r hl hr =>
    cases h : u 0 <;>
      simp [lift,Plan.log,Plan.answer,h,(hl (Fin.tail u)).1,(hl (Fin.tail u)).2,
        (hr (Fin.tail u)).1,(hr (Fin.tail u)).2,expand]

/-- Every reached decoded boundary is reached in order by the new log. -/
theorem boundary (P : Plan I A d) (s : S) (u : Tape d) (h : Record I)
    (p : h <+: P.log u (x s)) :
    a.expand s h <+: (a.lift P).log u (y s) := by
  rw [(a.run P s u).1]
  obtain ⟨t,e⟩ := p
  rw [← e]
  exact ⟨a.expand s t,by simp [expand]⟩

end Adapter

end Incidence.Transcript.Fair
