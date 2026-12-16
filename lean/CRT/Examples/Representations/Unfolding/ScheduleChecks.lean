module

public import CRT.Execution.Observers.Optimize
public import CRT.Examples.Representations.Unfolding.SixVertices

/-! # Small exact schedule certificates -/

@[expose] public section

namespace Incidence.OperandDAG.Six

def allWork : Finset (Fin 6) := {0,1,2,3,4,5}
def cone : Finset (Fin 6) := {0,1,2,3,4}

theorem cone_exact (v : Fin 6) : v ∈ cone ↔ serial.Reachable v := by
  rw [← not_iff_not, ← multiplicity_eq_zero_iff, (paths v).1]
  revert v
  decide

theorem all_orders : (serial.ports.orders 6 allWork).card = 8 := by decide

/-- Budget search independently certifies the threshold. -/
theorem budgets : serial.ports.fits allWork 2 = false ∧
    serial.ports.fits allWork 3 = true := by decide

theorem peaks : serial.ports.costs allWork = {3,4,5} := by decide

theorem pruned : serial.ports.costs cone = {3} := by decide


theorem policies : serial.ports.Closed allWork ∧ serial.ports.Closed cone := by
  have all : allWork = Finset.univ := by decide
  rw [all]
  exact ⟨serial.ports.closed_all, serial.ports.closed_cone (fun v => (cone_exact v).trans (serial.reachable_ports v))⟩

theorem minimum_three :
    ∃ h, serial.ports.minimum allWork h = 3 := by
  have h : (serial.ports.costs allWork).Nonempty := ⟨3,by rw [peaks]; decide⟩
  exact ⟨h,by decide +revert⟩

/-- Solving the budget problem recovers a witness including the dead gate. -/
theorem optimized : serial.ports.optimize allWork = some (3,[0,1,5,2,3,4]) := by decide

/-- A fixed tie breaker finds a legal order but can miss the optimum. -/
theorem greedy_peak :
    serial.ports.peak allWork allWork (serial.ports.greedy 6 allWork) = 5 := by decide

end Incidence.OperandDAG.Six

namespace Incidence.RootedPorts

/-- Three inputs feed a dead ternary gate. Only the first input is observed,
twice. The all-vertex policy pays for all three simultaneous operands. -/
def deadJoin : RootedPorts (Fin 4) where
  arity v := if v.val = 3 then 3 else 0
  operand _ i := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
  outputCount := 2
  output _ := 0

theorem deadJoin_closed : deadJoin.Closed {0} := by
  unfold Closed
  decide

theorem deadJoin_peaks :
    deadJoin.costs Finset.univ = {4} ∧ deadJoin.costs {0} = {1} := by decide

/-- A disconnected self-loop makes a complete execution impossible. -/
def hiddenLoop : RootedPorts Bool where
  arity v := if v then 1 else 0
  operand _ _ := true
  outputCount := 1
  output _ := false

theorem hiddenLoop_costs :
    hiddenLoop.costs Finset.univ = ∅ ∧ hiddenLoop.costs {false} = {1} := by decide

theorem hiddenLoop_reject : hiddenLoop.optimize Finset.univ = none ∧
    hiddenLoop.optimize {false} = some (1,[false]) := by decide

theorem hiddenLoop_paths : IsEmpty (hiddenLoop.Path true) ∧ Nonempty (Unique (hiddenLoop.Path false)) := by
  have h {v} (p : hiddenLoop.Path v) : v = false := by
    induction p with
    | root j => exact j.property.symm
    | step _ i ih =>
      subst_vars
      exact Fin.elim0 i.val
  refine ⟨⟨fun p => Bool.noConfusion (h p)⟩, ⟨⟨⟨.root ⟨⟨0,by decide⟩,rfl⟩⟩,?_⟩⟩⟩
  intro p
  cases p with
  | root j =>
    apply congrArg Path.root
    exact Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)
  | step _ i => exact Bool.noConfusion i.property

end Incidence.RootedPorts
