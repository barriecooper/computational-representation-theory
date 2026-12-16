module

public import CRT.Execution.Observers.ReplayTransport

/-! # Pure replay under a partial-store invariant -/

@[expose] public section

namespace Incidence.RootedPorts.Replay

variable {V W L A : Type} [DecidableEq V] [DecidableEq W]
  {P : RootedPorts V} {Q : RootedPorts W} (D : P.Decorated L)
  (op : L → (n : ℕ) → (Fin n → A) → A)

/-- Logical memory with stale cells. Only entries in the current availability
set are meaningful. The event observer separately accounts for allocation. -/
def execute : Plan V → (V → A) → (V → A)
  | [], x => x
  | (v,_)::us, x =>
    execute us (Function.update x v (op (D.label v) (P.arity v) fun i => x (P.operand v i)))

variable {D op} {s a t : Finset V} {us : Plan V} {x y : V → A}

theorem agrees (h : valid P s a us t = true) (sol : D.Solves op y)
    (start : ∀ v ∈ a, x v = y v) : ∀ v ∈ t, execute D op us x v = y v := by
  induction us generalizing a x with
  | nil =>
    rw [valid,decide_eq_true_eq] at h
    subst a
    exact start
  | cons u us ih =>
    obtain ⟨w,c⟩ := u
    rw [valid,Bool.and_eq_true] at h
    obtain ⟨_,_,inputs,sub,_⟩ := of_decide_eq_true h.1
    rw [execute]
    apply ih h.2
    intro v hv
    by_cases e : v = w
    · subst v
      rw [Function.update_self,sol w]
      exact congrArg _ (funext fun i => start _ (inputs i))
    rw [Function.update_of_ne e]
    exact start _ ((Finset.mem_insert.mp (sub hv)).resolve_left e)

theorem deterministic (h : valid P s ∅ us (Finset.univ.image P.output) = true)
    (wf : WellFounded P.toOperandPorts.Depends) (j : Fin P.outputCount) :
    execute D op us x (P.output j) = D.evaluate op wf (P.output j) :=
  agrees h (D.evaluate_solves op wf) (fun _ m => (Finset.notMem_empty _ m).elim) _
    (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- The fine diagram need not be ranked. Any two successful executions
agree on the ordered boundary when a compatible coarse solution exists. -/
theorem same_output {E : Q.Decorated L} (f : D.Map E) {z : W → A}
    (sol : E.Solves op z) {r : Finset W} {vs : Plan W}
    (fine : valid P s ∅ us (Finset.univ.image P.output) = true)
    (coarse : valid Q r ∅ vs (Finset.univ.image Q.output) = true)
    (x : V → A) (y : W → A) (j : Fin P.outputCount) :
    execute D op us x (P.output j) =
      execute E op vs y (Q.output (Fin.cast f.count j)) := by
  have l := agrees (x := x) fine (f.pull op sol) (by simp) _
    (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have r' := agrees (x := y) coarse sol (by simp) _
    (Finset.mem_image_of_mem _ (Finset.mem_univ (Fin.cast f.count j)))
  rw [l,r',f.output]
  rfl

end Incidence.RootedPorts.Replay
