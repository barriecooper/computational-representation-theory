module

public import CRT.Representations.Feedback.SelectTree

/-!
# Automatic cached purchase with minimum guaranteed pair budget
Use planned for the three outcomes and scans. The same counted bank
supplies planning, direct evaluation and the returned owner lookups.
-/

@[expose] public section
namespace Incidence.ChargedRunner
open Prim Join Cache
variable {I S T L O C : Type} [DecidableEq I] [Fintype I] [Fintype S] [DecidableEq S]
  [Fintype L] [Fintype T] [DecidableEq T] [AddMonoid C]
  (P : ChargedRunner S L O C) (Q : ChargedRunner T L O C)
  (M : Market I S T) (ids : List I)

/-- Outer failure is structural. On success report the optional purchase
and actual number of pair tests. -/
def planned :=
  let data := (measuredBank P M ids).1
  (Prim.select Q M.roots ids (direct M data)).map (evaluate M data)

/-- The selected shape as a separate inspection route. -/
def chosen := Prim.select Q M.roots ids (direct M (bank P M ids))

variable {P Q M ids} {ts : List T} (a : Ready P Q M ids ts)
include a

omit [Fintype I] in
/-- Cached and original input lists induce identical budgets. -/
theorem sameBudget (s : Shape I) :
    budget (direct M (bank P M ids)) s = budget (P.table M) s := by
  induction s with
  | tip => rfl
  | join l r b c =>
    rw [budget,budget,b,c]
    simp [direct,fetch_bank P M ids _ (a.base.listed _),prepared P M a.base.full]

/-- The cached run simulates the old solver on the chosen shape. -/
theorem simulation : planned P Q M ids =
    (chosen P Q M ids).map fun s => (P.purchase M s,(run (P.table M) s).2) := by
  simp only [planned,bank_calls,chosen]
  exact congrArg (fun f => Option.map f (chosen P Q M ids)) (funext (evaluated P M ids a.base.listed a.base.full))

/-- No tree exactly when ear recognition fails. Its trace remains available
by calling discover separately. -/
theorem unsupported : planned P Q M ids = none ↔ Q.traversal M.roots ids ts = none := by
  rw [simulation a,Option.map_eq_none_iff,chosen,absent _ _ _ _ a.base.listed,
    Q.recognises _ _ _ a.once a.base.listed a.states]
  rfl

/-- Every selected traversal meets all original purchase premises. -/
theorem validChosen {s : Shape I} (h : chosen P Q M ids = some s) : Valid P Q M s := by
  have k := (selected _ _ _ _ a.base.listed h).1
  exact ⟨a.base.hom,a.base.full,a.base.own,k.unique,fun i => (k.covers i).mpr trivial,k.running⟩

/-- Compare the budget with every certified traversal, including discovered ears. -/
theorem cheaper {s : Shape I} (h : chosen P Q M ids = some s) {u : Shape I}
    (v : Ears.Certified (fun i => Q.orbit (M.roots i)) Set.univ u) :
    (run (P.table M) s).2 ≤ budget (P.table M) s ∧
      budget (P.table M) s ≤ budget (P.table M) u := by
  refine ⟨(work _ _).2,?_⟩
  have t : Schedule I Set.univ (fun i j => linksOf u i j = true) := by
    rw [linksOf_eq]; exact v.exactLinks
  have b := (selected _ _ _ _ a.base.listed h).2 (linksOf u)
    ⟨t,(exact_iff _ _ _ t).mpr (by rw [linksOf_eq];exact v.running)⟩
  rw [linksOf_eq] at b
  rw [← sameBudget a,← sameBudget a,← second (Prim.regions Q M.roots ids).1 _ u,
    tally_eq _ _ v.unique]
  exact b

/-- Inner refusal is complete conditional on structural success. -/
theorem refusal : (∃ k, planned P Q M ids = some (none,k)) ↔
    Q.traversal M.roots ids ts ≠ none ∧ ¬ ∃ g, Allowed P Q M g := by
  rw [Ne,← unsupported a,simulation a]
  cases h : chosen P Q M ids with
  | none => simp
  | some s => simp [refused (validChosen a h)]

/-- The actual returned function satisfies the original charged laws and
candidate restrictions, with minimum storage bill. -/
theorem winnerPlanned {g : T → S} {n k : ℕ}
    (e : planned P Q M ids = some (some (g,n),k)) :
    Allowed P Q M g ∧ n = ∑ t, M.weight (g t) ∧
      ∀ z, Allowed P Q M z → n ≤ ∑ t, M.weight (z t) := by
  rw [simulation a] at e
  obtain ⟨s,h,b⟩ := Option.map_eq_some_iff.mp e
  exact purchased (validChosen a h) (Prod.mk.inj b).1

/-- Compare to any other valid direct schedule, allowing a change of owner. -/
theorem tariffAgreement {s u : Shape I} (h : chosen P Q M ids = some s)
    (payer : T → I) (v : Valid P Q { M with owner := payer } u) :
    (planned P Q M ids).map (fun z => z.1.map Prod.snd) =
      some ((P.purchase { M with owner := payer } u).map Prod.snd) := by
  rw [simulation a,h]
  simp only [Option.map_some]
  have c := validChosen a h
  cases f : P.purchase M s with
  | none =>
    rw [(refused v).mpr ((refused c).mp f)]
  | some z =>
    obtain ⟨g,m⟩ := z
    obtain ⟨a₁,b,k⟩ := purchased c f
    cases r : P.purchase { M with owner := payer } u with
    | none => exact ((refused v).mp r ⟨g,a₁⟩).elim
    | some y =>
      obtain ⟨x,n⟩ := y
      obtain ⟨p,q,t⟩ := purchased v r
      have eq : m = n := Nat.le_antisymm ((k x p).trans q.ge) ((t g a₁).trans b.ge)
      rw [eq]; rfl

/-- Compare all three outcomes with the original ear purchase. -/
theorem priceAutomatic :
    (planned P Q M ids).map (fun z => z.1.map Prod.snd) =
      (automatic P Q M ids ts).map (Option.map Prod.snd) := by
  unfold automatic
  cases e : Q.traversal M.roots ids ts with
  | none => rw [(unsupported a).mpr e];rfl
  | some s =>
    cases h : chosen P Q M ids with
    | none =>
      have z : planned P Q M ids = none := by rw [simulation a,h];rfl
      rw [(unsupported a).mp z] at e
      contradiction
    | some u => exact tariffAgreement a h M.owner (readyTree a e)

/-- The bag solver can use different payers, links and layout. -/
theorem priceBags [Inhabited S] {B : Type} [DecidableEq B]
    {other : List I} {links : I → I → Bool} {l : Bags.Layout I B} {w : ℕ}
    (payer : T → I) (d : Sparse P Q { M with owner := payer } other links)
    (v : Bags.Valid (problem P { M with owner := payer } other links) l w)
    (h : planned P Q M ids ≠ none) :
    (planned P Q M ids).map (fun z => z.1.map Prod.snd) =
      some ((buy P { M with owner := payer } other links l).map Prod.snd) := by
  rw [priceAutomatic a]
  exact compareAutomatic a payer d v (fun e => h ((unsupported a).mpr e))

end Incidence.ChargedRunner
