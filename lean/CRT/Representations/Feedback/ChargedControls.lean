module

public import CRT.Representations.Feedback.ChargedImage
public import CRT.Examples.Execution.EventErasureExamples
public import CRT.Analytic.Feedback.QuadraticBranches

/-!
# Two licensed experiments

Compare actual countdown observations and source charges one successful
step at a time. Separately, probe quadratic equilibria in root coordinates.
The branch experiments specify their own operations and permissions.
-/

@[expose] public section
namespace Incidence
namespace Instrumentation.EventErasure.Examples

/-- A request consumes one countdown step, carrying the observer memory.
Choose the full implementation or the scalar mask, each at its own tariff. -/
def meter (w : ℕ) (reduced : Bool) (o : EventObserver ExamplePacket) :
    ChargedRunner (ℕ × o.State) Unit (ℕ × o.State) ℕ where
  see := id
  step z _ :=
    let p := exampleProgram w
    match z.1 with
    | 0 => none
    | n+1 =>
      if reduced then
        some ((p.specialisedCost scalar (weights w) 1 (n+1)).total,p.run scalar o 1 (n+1) z.2)
      else some ((p.fullCost (weights w) 1 (n+1)).total,
        runObserved p.full.step o 1 (n+1) z.2)

/-- Incoming memory and the retained scalar agree at every width. -/
theorem retained (w n m : ℕ) :
    (meter w false sumScalar).step (n+1,m) () = some (w+6,n,m+(n+1)) ∧
    (meter w true sumScalar).step (n+1,m) () = some (11,n,m+(n+1)) := by
  constructor
  · have e : ((exampleProgram w).fullCost (weights w) 1 (n+1)).total = w+6 := by
      simp [Program.fullCost,Program.executionCost,exampleProgram,countdown,weights,Cost.add,Cost.total]
      omega
    rw [← e]
    rfl
  · rfl

/-- At width five the saved work exactly pays for selection on every word. -/
theorem balanced (n m : ℕ) :
    (meter 5 false sumScalar).Same (meter 5 true sumScalar) (n,m) (n,m) := by
  apply ChargedRunner.sound _ _ Eq _ rfl
  rintro ⟨_|n,m⟩ _ rfl
  · exact ⟨rfl,fun _ => Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨rfl,fun _ => Or.inr ⟨11,_,_,(retained 5 n m).1,(retained 5 n m).2,rfl⟩⟩

/-- At width eight the same scalar update is cheaper after erasure. -/
theorem savings (n m : ℕ) :
    (meter 8 false sumScalar).view (n+1,m) [()] = some (14,n,m+(n+1)) ∧
    (meter 8 true sumScalar).view (n+1,m) [()] = some (11,n,m+(n+1)) :=
  ⟨rfl,rfl⟩

/-- A different request accumulates the number of snapshot entries received. -/
abbrev entries : EventObserver ExamplePacket :=
  ⟨ℕ,0,fun x e => x + (e.second.getD []).length⟩

/-- Equal fees cannot restore the missing snapshot for this request. -/
theorem lost :
    (meter 5 false entries).view (1,0) [()] = some (11,0,5) ∧
    (meter 5 true entries).view (1,0) [()] = some (11,0,0) := ⟨rfl,rfl⟩

end Instrumentation.EventErasure.Examples
namespace QuadraticFeedback
noncomputable section
open Classical

/-- A free branch exchange at coefficient one. Optionally restrict the
domain to the root coordinate one. This is an experimental licence. -/
def exchange (restricted : Bool) : ChargedRunner ℂ Unit ℂ ℕ where
  see z := rootOf 1 z ^ 2
  step z _ := if restricted = true ∧ rootOf 1 z ≠ 1 then none
    else some (0,branchOf 1 (-(rootOf 1 z)))

/-- Every number of exchanges preserves the square on the entire complex carrier. -/
theorem invisible_sign (z t : ℂ) (h : inputOf 1 z = inputOf 1 t) :
    (exchange false).Same (exchange false) z t := by
  refine ChargedRunner.sound _ _ (fun x y => rootOf 1 x ^ 2 = rootOf 1 y ^ 2) ?_
    (by rw [rootOf_sq,rootOf_sq,h])
  intro x y e
  refine ⟨e,fun _ => Or.inr ⟨0,_,_,rfl,rfl,?_⟩⟩
  simp [rootOf_branchOf one_ne_zero,e]

/-- At input zero both branches read one. Restricting exchange separates
a successful zero-cost request from rejection. -/
theorem permission :
    let z := branchOf 1 1
    let t := branchOf 1 (-1)
    inputOf 1 z = inputOf 1 t ∧
    (exchange true).see z = (exchange true).see t ∧
    (exchange true).view z [()] = some (0,1) ∧
    (exchange true).view t [()] = none := by
  dsimp only
  norm_num [exchange,ChargedRunner.view,rootOf_branchOf one_ne_zero,
    inputOf,branchOf,rootOf]

end
end QuadraticFeedback
end Incidence
