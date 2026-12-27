module

public import CRT.Representations.Feedback.TariffResult
public import CRT.Representations.Feedback.PathPurchase

/-!
# Changing every colour while retaining all pair counts

On the forced path a tariff can favour either constant colour. This
exercises actual decoded functions, independently of the benchmark.
-/

@[expose] public section
namespace Incidence.SharedPath
open ChargedRunner

/-- Zero for the preferred colour, one otherwise. -/
def favour (n : ℕ) (b : Bool) (x : State n) := if x.2 = b then 0 else 1

private theorem exactColour (n : ℕ) (route : Route) (b : Bool) :
    ∃ k, answer (prepareStage (lift n) (base n) (market n) (ids n) (states n) route)
        (favour n b) = some (some ((fun t => (t,b)),0),k) := by
  have a := ready n
  let M := {market n with weight := favour n b}
  have good : ∃ g m, automatic (lift n) (base n) M (ids n) (states n) = some (some (g,m)) := by
    cases e : automatic (lift n) (base n) M (ids n) (states n) with
    | none => exact ((forecast n).2 (Option.map_eq_none_iff.mp e)).elim
    | some z =>
      cases z with
      | none => exact (((noSection (a.reprice (favour n b))).mp e).2 ⟨_,constant n b⟩).elim
      | some p => exact ⟨p.1,p.2,rfl⟩
  obtain ⟨_,_,good⟩ := good
  have v := stagedPrice a (favour n b) route
  rw [good] at v
  cases e : answer (prepareStage (lift n) (base n) (market n) (ids n) (states n) route)
      (favour n b) with
  | none => simp [e] at v
  | some p =>
    obtain ⟨_|⟨g,m⟩,k⟩ := p
    · simp [e] at v
    obtain ⟨h,d,l⟩ := stagedWinner a (favour n b) route e
    have free := l _ (constant n b)
    simp [favour] at free
    have eq : g = fun t => (t,b) := by
      funext t
      refine Prod.ext (h.1.1 t) ?_
      have zero := d.symm.trans free
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at zero
      simpa [favour] using (Nat.add_eq_zero_iff.mp zero).1
    exact ⟨k,by rw [eq,free]⟩

/-- All three routes reverse the full function on the same number of tests. -/
theorem switchColour (n : ℕ) (route : Route) :
    ∃ k, ∀ b, answer (prepareStage (lift n) (base n) (market n) (ids n) (states n) route)
        (favour n b) = some (some ((fun t => (t,b)),0),k) := by
  obtain ⟨k,h⟩ := exactColour n route false
  refine ⟨k,fun b => ?_⟩
  obtain ⟨l,e⟩ := exactColour n route b
  have a := (sameScans (favour n b) (ready n) route).trans
    (sameScans (favour n false) (ready n) route).symm
  simp [e,h] at a
  rw [e,a]

end Incidence.SharedPath
