module

public import CRT.Execution.Observers.Recompute

/-! # Saving a slot by recomputing a charged source -/

@[expose] public section

namespace Incidence.ReplayChecks
open RootedPorts RootedPorts.Replay

def inputs : Fin 6 → List (Fin 6)
  | 0 => []
  | 1 => [0]
  | 2 => [1]
  | 3 => [1]
  | 4 => [2,3]
  | 5 => [4,0]

def net : RootedPorts (Fin 6) :=
  ⟨⟨fun v => (inputs v).length,fun v => (inputs v).get⟩,1,fun _ => 5⟩

def plan : Plan (Fin 6) :=
  [(0,{0}),(1,{1}),(2,{1,2}),(3,{2,3}),(4,{4}),(0,{4,0}),(5,{5})]

theorem replay :
    valid net Finset.univ ∅ plan (Finset.univ.image net.output) = true ∧
      high ∅ plan = 3 ∧ plan.length = 7 := by decide

theorem strict :
    (∀ xs, net.Legal Finset.univ xs → 3 < net.peak Finset.univ Finset.univ xs) ∧
    ∃ xs, net.Legal Finset.univ xs ∧ net.peak Finset.univ Finset.univ xs = 4 := by
  have fail : net.fits Finset.univ 3 = false := by decide
  have pass : net.fits Finset.univ 4 = true := by decide
  have lower (xs) (l : net.Legal Finset.univ xs) : 3 < net.peak Finset.univ Finset.univ xs := by
    by_contra! h
    have := (net.fits_iff _ _).mpr ⟨xs,l,h⟩
    simp [fail] at this
  obtain ⟨xs,l,k⟩ := (net.fits_iff _ _).mp pass
  exact ⟨lower,xs,l,le_antisymm k (lower xs l)⟩

end Incidence.ReplayChecks
