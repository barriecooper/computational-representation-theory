module

public import CRT.Representations.Feedback.Discover

/-!
# Automatic purchase on a discovered support

Use automatic with a complete base enumeration and reaching payers.
Outer none means recognition failed. Inner none certifies refusal
only after a successful recognition. The winner is a function and bill.
-/

@[expose] public section
namespace Incidence.ChargedRunner
open Join Cache
variable {I S T L O C : Type} [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype L] [Fintype T] [DecidableEq T] [AddMonoid C]
  (P : ChargedRunner S L O C) (Q : ChargedRunner T L O C)
  (M : Market I S T) (ids : List I) (ts : List T)

/-- Discover using only the base and invoke the certified root solver
only on success. No graph, traversal or decomposition is an input. -/
def automatic := (Q.traversal M.roots ids ts).map (P.purchase M)

/-- Semantic and enumeration prerequisites. The constant relation in
Safe imposes no overlap obligations and is never enumerated. -/
structure Ready (P : ChargedRunner S L O C) (Q : ChargedRunner T L O C)
    (M : Market I S T) (ids : List I) (ts : List T) : Prop where
  /-- Projection, state coverage, index coverage and reaching payers. -/
  base : Safe P Q M ids (fun _ _ => true)
  /-- Exactly one occurrence of every label. -/
  once : ids.Nodup
  /-- All base states are tested. -/
  states : ∀ t, t ∈ ts

variable {P Q M ids ts} (a : Ready P Q M ids ts)
include a

/-- Recognition failure excludes all uniform tree supports, independently
of whether a section happens to exist for this lift. -/
theorem noTree :
    automatic P Q M ids ts = none ↔ ¬ ∃ e : I → I → Bool,
      Schedule I Set.univ (fun i j => e i j = true) ∧ Q.Support M.roots e := by
  rw [automatic,Option.map_eq_none_iff]
  exact Q.recognises _ _ _ a.once a.base.listed a.states

omit [Fintype S] [DecidableEq S] in
/-- Successful discovery discharges every structural solver premise. -/
theorem readyTree {s : Shape I} (e : Q.traversal M.roots ids ts = some s) :
    Valid P Q M s := by
  have k := Q.discovered _ _ _ a.once a.base.listed a.states e
  exact ⟨a.base.hom,a.base.full,a.base.own,k.unique,fun i => (k.covers i).mpr trivial,k.running⟩

/-- Refusal distinguishes an empty market from an unsupported incidence system. -/
theorem noSection : automatic P Q M ids ts = some none ↔
    Q.traversal M.roots ids ts ≠ none ∧ ¬ ∃ g, Allowed P Q M g := by
  unfold automatic
  cases e : Q.traversal M.roots ids ts with
  | none => simp
  | some s => simp [refused (readyTree a e)]

/-- The actual function meets the charged laws and minimises the original bill. -/
theorem cheapest {g : T → S} {n : ℕ} (e : automatic P Q M ids ts = some (some (g,n))) :
    Allowed P Q M g ∧ n = ∑ t, M.weight (g t) ∧
      ∀ z, Allowed P Q M z → n ≤ ∑ t, M.weight (z t) := by
  obtain ⟨_,h,k⟩ := Option.map_eq_some_iff.mp e
  exact purchased (readyTree a h) k

/-- After recognition, any certified sparse bag solve with the same
allowed class and prices agrees, even with another payer and tied optima. -/
theorem compareAutomatic [Fintype I] [Inhabited S] {B : Type} [DecidableEq B]
    {other : List I} {links : I → I → Bool} {l : Bags.Layout I B} {w : ℕ}
    (payer : T → I) (d : Sparse P Q { M with owner := payer } other links)
    (v : Bags.Valid (problem P { M with owner := payer } other links) l w)
    (h : Q.traversal M.roots ids ts ≠ none) :
    (automatic P Q M ids ts).map (Option.map Prod.snd) =
      some ((buy P { M with owner := payer } other links l).map Prod.snd) := by
  unfold automatic
  cases e : Q.traversal M.roots ids ts with
  | none => contradiction
  | some s =>
    have c := readyTree a e
    simp only [Option.map_some]
    cases f : P.purchase M s with
    | none =>
      rw [(Sparse.declined d v).mpr ((refused c).mp f)]
    | some z =>
      obtain ⟨g,m⟩ := z
      obtain ⟨u,b,k⟩ := purchased c f
      cases r : buy P { M with owner := payer } other links l with
      | none => exact ((Sparse.declined d v).mp r ⟨g,u⟩).elim
      | some y =>
        obtain ⟨x,n⟩ := y
        obtain ⟨p,q,t⟩ := Sparse.bought d v r
        have eq : m = n := Nat.le_antisymm ((k x p).trans q.ge) ((t g u).trans b.ge)
        rw [eq]; rfl

end Incidence.ChargedRunner
