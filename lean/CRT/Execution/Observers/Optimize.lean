module

public import CRT.Execution.Observers.Frontier

/-! # Recover an optimal execution from the budget oracle -/

@[expose] public section

namespace Incidence.RootedPorts

variable {V : Type*} [LinearOrder V] (P : RootedPorts V)

def candidates (s r : Finset V) (b : Nat) :=
  r.filter fun v => P.ready r v = true ∧ P.finish s (r.erase v) b = true

/-- The linear order breaks ties among choices that still permit completion. -/
def backtrack (s : Finset V) (b : Nat) : Nat → Finset V → List V
  | 0, _ => []
  | n+1, r =>
    let c := P.candidates s r b
    if h : c.Nonempty then
      let v := c.min' h
      v :: backtrack s b n (r.erase v)
    else []

theorem backtrack_spec (s : Finset V) (b : Nat) (r : Finset V)
    (h : P.finish s r b = true) :
    P.Legal r (P.backtrack s b r.card r) ∧ P.peak s r (P.backtrack s b r.card r) ≤ b := by
  induction r using Finset.strongInductionOn with
  | _ r ih =>
    obtain ⟨xs,l,bound⟩ := (P.finish_iff _ _ _).mp h
    cases l with
    | nil => exact ⟨.nil,Nat.zero_le _⟩
    | @cons r v xs m ok tail =>
      rw [peak,max_le_iff] at bound
      have ex : (P.candidates s r b).Nonempty :=
        ⟨v,Finset.mem_filter.mpr ⟨m,ok,(P.finish_iff _ _ _).mpr ⟨xs,tail,bound.2⟩⟩⟩
      obtain ⟨mem,good,feasible⟩ := Finset.mem_filter.mp (Finset.min'_mem _ ex)
      have step := ih _ (Finset.erase_ssubset mem) feasible
      have pos := Finset.card_pos.mpr (show r.Nonempty from ⟨v,m⟩)
      cases e : r.card with
      | zero => omega
      | succ n =>
        rw [Finset.card_erase_of_mem mem,e,Nat.add_sub_cancel] at step
        rw [backtrack]
        split
        · exact ⟨.cons mem good step.1,max_le bound.1 step.2⟩
        · contradiction

def budgets (s : Finset V) := (Finset.range (s.card+1)).filter fun b => P.fits s b = true

/-- Return none exactly when dependencies induced on the chosen work contain a cycle. For physical execution callers
must choose a dependency-closed set containing all outputs. -/
def optimize (s : Finset V) : Option (Nat × List V) :=
  if h : (P.budgets s).Nonempty then
    let b := (P.budgets s).min' h
    some (b,P.backtrack s b s.card s)
  else none

theorem optimize_spec (s : Finset V) :
    match P.optimize s with
    | none => ¬ ∃ xs, P.Legal s xs
    | some (b,xs) => P.Legal s xs ∧ P.peak s s xs = b ∧
        ∀ ys, P.Legal s ys → b ≤ P.peak s s ys := by
  have member (ys : List V) (l : P.Legal s ys) : P.peak s s ys ∈ P.budgets s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (P.peak_le l (Finset.Subset.refl _))),
      (P.fits_iff _ _).mpr ⟨ys,l,le_rfl⟩⟩
  unfold optimize
  by_cases h : (P.budgets s).Nonempty
  · rw [dite_eq_left h]
    let b := (P.budgets s).min' h
    have f : P.fits s b = true := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    obtain ⟨l,u⟩ := P.backtrack_spec s b s f
    have lower (ys) (k : P.Legal s ys) : b ≤ P.peak s s ys :=
      Finset.min'_le _ _ (member ys k)
    exact ⟨l,le_antisymm u (lower _ l),lower⟩
  · rw [dite_eq_right h]
    exact fun ⟨ys,l⟩ => h ⟨_,member ys l⟩

open Instrumentation

/-- End-to-end certificate from a successful optimizer result to observed
peak, final distinct output slots and comparison with every legal order. -/
theorem optimize_observed {s : Finset V} (closed : P.Closed s)
    {b : Nat} {xs : List V} (h : P.optimize s = some (b,xs)) :
    P.Legal s xs ∧ (P.events s s xs).foldl LiveUsage.tick LiveUsage.observer.initial =
      some ⟨(Finset.univ.image P.output).card,b⟩ ∧
    ∀ ys, P.Legal s ys → b ≤ P.peak s s ys := by
  have spec := P.optimize_spec s
  rw [h] at spec
  obtain ⟨l,e,lower⟩ := spec
  exact ⟨l,by rw [P.observe closed l,e],lower⟩

end Incidence.RootedPorts
