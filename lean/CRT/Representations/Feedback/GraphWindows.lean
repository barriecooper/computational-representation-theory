module

public import CRT.Foundations.DAG.Multigraph
public import CRT.Representations.Feedback.TimeExpansion

/-! # Delayed edge windows and fixed initial banks -/

@[expose] public section

namespace Incidence.AffineGraph.Graph

variable {V E A : Type*} (G : Graph V E)

/-- Every edge is delayed by one tick. No finiteness of the spatial graph
is imposed. There are n transitions and n+1 banks of values. -/
def window (n : Nat) : Graph (Fin (n+1) × V) (Fin n × E) where
  source e := (e.1.castSucc,G.source e.2)
  target e := (e.1.succ,G.target e.2)

def forgetTime (n : Nat) : (G.window n).Map G :=
  ⟨Prod.snd,Prod.snd,fun _ => rfl,fun _ => rfl⟩

theorem window_acyclic (n : Nat) :
    InterfacePaths.Acyclic (fun a b => ∃ e,
      (G.window n).source e = a ∧ (G.window n).target e = b) := by
  apply InterfacePaths.acyclic_of_time_rank _ (fun v => v.1.val) (fun _ => 0)
  rintro _ _ ⟨e,rfl,rfl⟩
  exact .inl (Nat.lt_succ_self _)

/-- Unrolling is equivalently a sequence of compatible transitions.
The initial bank is data, and can obstruct existence. -/
def trajectories (n : Nat) (R : E → A → A → Prop) (init : V → A) :
    {x // (G.window n).Satisfies (fun e => R e.2) x ∧ ∀ v, x (0,v) = init v} ≃
    {s : Fin (n+1) → V → A // (∀ k : Fin n, ∀ e,
      R e (s k.castSucc (G.source e)) (s k.succ (G.target e))) ∧ s 0 = init} where
  toFun x := ⟨fun k v => x.val (k,v),fun k e => x.property.1 (k,e),funext x.property.2⟩
  invFun s := ⟨fun p => s.val p.1 p.2,fun e => s.property.1 e.1 e.2,congrFun s.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Stationary assignments give constant trajectories, with their own initial bank. -/
theorem constant_window (n : Nat) {R : E → A → A → Prop} {x : V → A}
    (h : G.Satisfies R x) :
    (G.window n).Satisfies (fun e => R e.2) (fun p => x p.2) :=
  (G.forgetTime n).pull h

end Incidence.AffineGraph.Graph

namespace Incidence.TimeExpansion

variable {S : Signature} (B : Slice S)

/-- Restrict the existing assignment comparison to a specified initial bank,
retaining the occurrence witnesses even at horizon zero. -/
def Slice.initialEquiv (n : Nat) (M : Model S)
    (init : ∀ s, B.StateWire s → M.Vertex s) :
    {a : Assignment (B.expand n) M // ∀ s w, a.vertex s (.inr (0,w)) = init s w} ≃
    {p : B.Schedule n M // ∀ s w, p.state s 0 w = init s w} :=
  (B.assignmentEquiv n M).subtypeEquiv fun _ => Iff.rfl

end Incidence.TimeExpansion
