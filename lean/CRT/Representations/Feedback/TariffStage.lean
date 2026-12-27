module

public import CRT.Representations.Feedback.TariffScan
public import CRT.Representations.Feedback.PlannedPurchase
public import CRT.Representations.Feedback.Replan

/-!
# Stage a purchase once, then change only the tariff

Use prepareStage to retain a shape and an evaluator closed over the fixed
runner and market. No new market can be supplied at query time.
Outer failure is structural. Each successful stage reports actual
tests alongside the optional section and price.
-/

@[expose] public section
namespace Incidence.ChargedRunner
open Join Cache
variable {I S T L O C : Type} [DecidableEq I] [Fintype I] [Fintype S] [DecidableEq S]
  [Fintype L] [Fintype T] [DecidableEq T] [AddMonoid C]

/-- Separate concrete preparation from tree selection. -/
inductive Route where
  /-- Ear tree, fresh concrete exploration on every evaluation. -/
  | fresh
  /-- Same ear tree, retain the prepared concrete rows. -/
  | cached
  /-- Retain the prepared rows and the minimum-budget tree. -/
  | selected
  deriving DecidableEq

/-- A recognised shape and its price-only continuation. -/
structure Stage (I S T : Type) where
  /-- Exposed for inspection and accounting. -/
  shape : Shape I
  /-- Returns refusal or a function and bill, plus the actual scan count. -/
  ask : (S → ℕ) → Option ((T → S) × ℕ) × ℕ

variable (P : ChargedRunner S L O C) (Q : ChargedRunner T L O C)
  (M : Market I S T) (ids : List I) (ts : List T)

/-- Fuse the fresh purchase with counting to avoid running it twice. -/
def freshRun (s : Shape I) :=
  let z := run (P.table M) s
  ((best z.1).map (fun p => (P.decode M p.pick,p.bill)),z.2)

/-- Retain only the data needed by the chosen strategy. Both cached
routes prepare the same bank once, even on structural failure. -/
def prepareStage (route : Route) : Option (Stage I S T) :=
  match route with
  | .fresh => (Q.traversal M.roots ids ts).map fun s =>
      ⟨s,fun w => freshRun P {M with weight := w} s⟩
  | .cached =>
    let data := (measuredBank P M ids).1
    (Q.traversal M.roots ids ts).map fun s =>
      ⟨s,fun w => evaluate {M with weight := w} data s⟩
  | .selected =>
    let data := (measuredBank P M ids).1
    (Prim.select Q M.roots ids (direct M data)).map fun s =>
      ⟨s,fun w => evaluate {M with weight := w} data s⟩

/-- Apply a staged query without collapsing the two kinds of failure. -/
def answer (z : Option (Stage I S T)) (w : S → ℕ) := z.map fun a => a.ask w

variable (w : S → ℕ)

omit [Fintype I] [DecidableEq I] [Fintype T] [AddMonoid C] in
/-- Only the price changes, so even the ordered row payloads are identical. -/
theorem bankFixed :
    bank P {M with weight := w} ids = bank P M ids := rfl

omit [AddMonoid C] in
/-- A repriced selected query agrees exactly with a new planned purchase. -/
theorem selectedAgain :
    answer (prepareStage P Q M ids ts .selected) w = planned P Q {M with weight := w} ids := by
  simp only [answer,prepareStage,planned,bank_calls,Option.map_map,bankFixed]
  rw [Prim.reuse ids Q M.roots (direct M (bank P M ids))
    (direct {M with weight := w} (bank P M ids)) (fun _ => rfl)]
  rfl

omit [AddMonoid C] in
/-- Fresh staging only retains the traversal. Readback matches automatic. -/
theorem freshAgain :
    (answer (prepareStage P Q M ids ts .fresh) w).map Prod.fst =
      automatic P Q {M with weight := w} ids ts := by
  simp only [answer,prepareStage,Option.map_map]
  rfl

variable {P Q M ids ts} (a : Ready P Q M ids ts)
include a

/-- The ear baseline preserves the exact winner, tie order and pair count. -/
theorem cachedAgain :
    answer (prepareStage P Q M ids ts .cached) w = answer (prepareStage P Q M ids ts .fresh) w := by
  simp only [answer,prepareStage,bank_calls,Option.map_map]
  rw [← bankFixed P M ids w]
  exact congrArg (fun f => Option.map f (Q.traversal M.roots ids ts))
    (funext (evaluated P {M with weight := w} ids a.base.listed a.base.full))

omit a [AddMonoid C] [Fintype I] in
private theorem fixedScan (s : Shape I) (u : distinct s) :
    (freshRun P {M with weight := w} s).2 = (freshRun P M s).2 :=
  (Join.stable (P.table {M with weight := w}) (P.table M) s (visible u) (fun _ _ => rfl) (fun _ _ _ => rfl)).2

/-- Repricing never changes the observed scan count, including on refusal. -/
theorem sameScans (route : Route) :
    (answer (prepareStage P Q M ids ts route) w).map Prod.snd =
    (answer (prepareStage P Q M ids ts route) M.weight).map Prod.snd := by
  have ear (v : S → ℕ) :
      (answer (prepareStage P Q M ids ts .fresh) v).map Prod.snd =
      (answer (prepareStage P Q M ids ts .fresh) M.weight).map Prod.snd := by
    unfold answer prepareStage
    cases e : Q.traversal M.roots ids ts with
    | none => rfl
    | some s => exact congrArg some (fixedScan (P := P) (M := M) v s (readyTree a e).unique)
  cases route with
  | fresh => exact ear w
  | cached => rw [cachedAgain w a,cachedAgain M.weight a]; exact ear w
  | selected =>
    simp only [answer,prepareStage,bank_calls]
    rw [← show chosen P Q M ids = Prim.select Q M.roots ids (direct M (bank P M ids)) from rfl]
    cases e : chosen P Q M ids with
    | none => rfl
    | some s => exact congrArg some ((Join.stable
        (direct {M with weight := w} (bank P M ids)) (direct M (bank P M ids)) s
        (visible (validChosen a e).unique) (fun _ _ => rfl) (fun _ _ _ => rfl)).2)

end Incidence.ChargedRunner
