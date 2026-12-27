module

public import CRT.Representations.Feedback.TariffStage

/-!
# Reading all three outcomes after repricing

Use stagedPrice for the two layers of optionality and stagedWinner
for a returned witness. These statements do not identify tied winners
across different shapes.
-/

@[expose] public section
namespace Incidence.ChargedRunner
variable {I S T L O C : Type} [AddMonoid C]
  {P : ChargedRunner S L O C} {Q : ChargedRunner T L O C}
  {M : Market I S T} {ids : List I} {ts : List T}
  (a : Ready P Q M ids ts) (w : S → ℕ)
include a

/-- Changing only prices preserves all projection and enumeration premises. -/
theorem Ready.reprice : Ready P Q {M with weight := w} ids ts :=
  ⟨⟨a.base.hom,a.base.full,a.base.listed,a.base.own,a.base.overlap⟩,a.once,a.states⟩

variable [DecidableEq I] [Fintype I] [Fintype S] [DecidableEq S]
  [Fintype L] [Fintype T] [DecidableEq T]

/-- Preserve structural failure, refusal and minimum storage price for every query. -/
theorem stagedPrice (route : Route) :
    (answer (prepareStage P Q M ids ts route) w).map (fun z => z.1.map Prod.snd) =
      (automatic P Q {M with weight := w} ids ts).map (Option.map Prod.snd) := by
  have h := congrArg (Option.map (Option.map Prod.snd)) (freshAgain P Q M ids ts w)
  rw [Option.map_map] at h
  cases route with
  | fresh => exact h
  | cached => rw [cachedAgain w a]; exact h
  | selected => rw [selectedAgain]; exact priceAutomatic (a.reprice w)

/-- The returned function obeys the charged laws and attains the repriced minimum. -/
theorem stagedWinner (route : Route) {g : T → S} {m k : ℕ}
    (e : answer (prepareStage P Q M ids ts route) w = some (some (g,m),k)) :
    Allowed P Q M g ∧ m = ∑ t, w (g t) ∧
      ∀ z, Allowed P Q M z → m ≤ ∑ t, w (z t) := by
  have h : answer (prepareStage P Q M ids ts .fresh) w = some (some (g,m),k) →
      Allowed P Q M g ∧ m = ∑ t, w (g t) ∧
        ∀ z, Allowed P Q M z → m ≤ ∑ t, w (z t) := by
    intro f
    exact cheapest (a.reprice w) (by rw [← freshAgain P Q M ids ts w,f]; rfl)
  cases route with
  | fresh => exact h e
  | cached => rw [cachedAgain w a] at e; exact h e
  | selected => rw [selectedAgain] at e; exact winnerPlanned (a.reprice w) e

end Incidence.ChargedRunner
