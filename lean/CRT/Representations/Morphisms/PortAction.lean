module

public import CRT.Foundations.DAG.Transport
public import Mathlib.LinearAlgebra.Pi

/-! # Pullbacks for ordered ports, including the missing-port test

A substitution sends each source vertex to one target vertex, preserving the order of
operands. Observations pull back in the reverse direction. To lift a linear map back to
syntax one must recover actual vertex choices, not merely linear combinations of them.
-/

@[expose] public section
namespace Incidence.RootedPorts
variable {V W U k : Type} [Field k] {P : RootedPorts V} {Q : RootedPorts W}
  {R : RootedPorts U}

/-- Read the value at operand number n, returning zero when the port is absent. On the constant
one function this distinguishes an absent port from a present one. -/
def port (P : RootedPorts V) (n : ℕ) : (V → k) →ₗ[k] (V → k) where
  toFun x v := if h : n < P.arity v then x (P.operand v ⟨n,h⟩) else 0
  map_add' := by intros; funext v; simp only [Pi.add_apply]; split <;> simp
  map_smul' := by intros; funext v; simp only [RingHom.id_apply,Pi.smul_apply]; split <;> simp

/-- Copy a target signal back along the vertex map. Several source vertices may read the same
target coordinate. -/
def pull (f : Substitution P Q) : (W → k) →ₗ[k] (V → k) where
  toFun x v := x (f.vertex v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_id : pull (k := k) (Substitution.id P) = LinearMap.id := rfl

theorem pull_comp (f : Substitution P Q) (g : Substitution Q R) :
    pull (k := k) (g.comp f) = (pull f).comp (pull g) := rfl

theorem pull_port (f : Substitution P Q) (n : ℕ) (x : W → k) :
    pull f (port Q n x) = port P n (pull f x) := by
  funext v
  change (if h : n < Q.arity (f.vertex v) then x _ else 0) =
    (if h : n < P.arity v then x _ else 0)
  by_cases h : n < P.arity v
  · rw [dite_eq_left h,dite_eq_left (show n < Q.arity (f.vertex v) by rw [← f.arity]; exact h)]
    exact congrArg x (f.operand v ⟨n,h⟩)
  rw [dite_eq_right h,dite_eq_right (show ¬ n < Q.arity (f.vertex v) by rw [← f.arity]; exact h)]

theorem separate_vertex {v w : V} (e : ∀ x : V → k, x v = x w) : v = w := by
  classical
  by_contra h
  simpa [Ne.symm h] using e (fun u => if u = v then 1 else 0)

/-- Signals separate vertices, so equality on every pulled-back signal forces equality of
substitutions. This gives uniqueness when a lift exists. -/
theorem faithful (f g : Substitution P Q) (e : pull (k := k) f = pull g) : f = g := by
  have a : f.vertex = g.vertex := funext fun v =>
    separate_vertex (k := k) fun x => congrFun (DFunLike.congr_fun e x) v
  cases f
  cases g
  cases a
  rfl

/-- Match the ordered list of outputs including its length. Commuting with the internal port maps
alone does not specify which outputs are exposed. -/
def Boundary (P : RootedPorts V) (Q : RootedPorts W) (b : (W → k) →ₗ[k] (V → k)) :=
  ∃ e : P.outputCount = Q.outputCount, ∀ j x,
    b x (P.output j) = x (Q.output (Fin.cast e j))

/-- Ordered substitution requires three tests. Respect each port, preserve the output boundary
and have every row evaluate at a single target vertex for all signals. The last quantifier
forbids choosing a different vertex for each input. -/
theorem lift_iff (b : (W → k) →ₗ[k] (V → k)) :
    (∃ f : Substitution P Q, pull f = b) ↔
      (∀ n x, b (port Q n x) = port P n (b x)) ∧ Boundary P Q b ∧
      ∀ v, ∃ w, ∀ x, b x v = x w := by
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨pull_port f,⟨f.count,fun j x => congrArg x (f.output j).symm⟩,
      fun v => ⟨f.vertex v,fun _ => rfl⟩⟩
  rintro ⟨comm,⟨count,out⟩,rows⟩
  choose a ha using rows
  have test (v : V) (n : ℕ) (x : W → k) := congrFun (comm n x) v
  have ar (v : V) : P.arity v = Q.arity (a v) := by
    have e (n : ℕ) := test v n (fun _ => 1)
    simp only [ha,port,LinearMap.coe_mk,AddHom.coe_mk] at e
    rcases lt_trichotomy (P.arity v) (Q.arity (a v)) with h|h|h
    · simpa [h] using e (P.arity v)
    · exact h
    · simpa [h] using e (Q.arity (a v))
  refine ⟨⟨a,ar,?_,count,?_⟩,LinearMap.ext fun x => funext fun v => (ha v x).symm⟩
  · intro v i
    apply separate_vertex (k := k)
    intro x
    have e := test v i.val x
    have h : i.val < Q.arity (a v) := (ar v) ▸ i.isLt
    simp only [ha,port,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left h,dite_eq_left i.isLt] at e
    exact e
  · intro j
    exact separate_vertex (k := k) fun x => (out j x).symm.trans (ha _ _)

end Incidence.RootedPorts
