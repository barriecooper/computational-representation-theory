module

public import CRT.Foundations.DAG.Graph
public import CRT.Foundations.DAG.Intrinsic

/-! # Directed multigraphs before ordering, boundaries or local finiteness -/

@[expose] public section

namespace Incidence


open AffineGraph

variable {V E W F X Y : Type*}

/-- Realize each consumer port as an edge from the operand to the consumer. -/
def OperandPorts.graph (P : OperandPorts V) : Graph V P.Edge where
  source e := P.operand e.1 e.2
  target e := e.1

namespace AffineGraph.Graph

variable {G : Graph V E} {H : Graph W F} {K : Graph X Y}

/-- Both maps may identify occurrences. -/
structure Map (G : Graph V E) (H : Graph W F) where
  vertex : V → W
  edge : E → F
  source : ∀ e, H.source (edge e) = vertex (G.source e)
  target : ∀ e, H.target (edge e) = vertex (G.target e)

def Map.id (G : Graph V E) : G.Map G := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩

def Map.comp (g : H.Map K) (f : G.Map H) : G.Map K where
  vertex := g.vertex ∘ f.vertex
  edge := g.edge ∘ f.edge
  source e := (g.source _).trans (congrArg _ (f.source e))
  target e := (g.target _).trans (congrArg _ (f.target e))

/-- A change of names is invertible on edges as well as vertices. -/
structure Iso (G : Graph V E) (H : Graph W F) where
  vertex : V ≃ W
  edge : E ≃ F
  source : ∀ e, H.source (edge e) = vertex (G.source e)
  target : ∀ e, H.target (edge e) = vertex (G.target e)

def Iso.map (i : G.Iso H) : G.Map H := ⟨i.vertex,i.edge,i.source,i.target⟩

def Iso.symm (i : G.Iso H) : H.Iso G where
  vertex := i.vertex.symm
  edge := i.edge.symm
  source e := by apply i.vertex.injective; simp [← i.source]
  target e := by apply i.vertex.injective; simp [← i.target]

def Iso.trans (i : G.Iso H) (j : H.Iso K) : G.Iso K :=
  ⟨i.vertex.trans j.vertex,i.edge.trans j.edge,(j.map.comp i.map).source,
    (j.map.comp i.map).target⟩

/-- A boundary can have any index type. Each walk is finite by construction. -/
inductive Walk (G : Graph V E) {B : Type*} (out : B → V) : V → Type _ where
  | root (b : B) : Walk G out (out b)
  | step {v} (p : Walk G out v) (e : E) (h : G.target e = v) : Walk G out (G.source e)

/-- Relational constraints allow multiple solutions, or none. -/
def Satisfies (G : Graph V E) {A : Type*} (R : E → A → A → Prop) (x : V → A) :=
  ∀ e, R e (x (G.source e)) (x (G.target e))

theorem Map.pull {A : Type*} (f : G.Map H) {R : F → A → A → Prop} {x : W → A}
    (h : H.Satisfies R x) : G.Satisfies (R ∘ f.edge) (x ∘ f.vertex) := by
  intro e
  simpa [f.source, f.target] using h (f.edge e)

/-- The local finiteness witness and port order are additional structure. -/
structure Ordering (G : Graph V E) where
  arity : V → Nat
  incoming : ∀ v, Fin (arity v) ≃ {e // G.target e = v}

def Ordering.ports (o : G.Ordering) : OperandPorts V where
  arity := o.arity
  operand v i := G.source (o.incoming v i).val

/-- Flattening the ordered fibres recovers all edge identities. -/
def Ordering.recover (o : G.Ordering) : o.ports.graph.Iso G where
  vertex := Equiv.refl _
  edge := (Equiv.sigmaCongrRight o.incoming).trans (Equiv.sigmaFiberEquiv G.target)
  source _ := rfl
  target e := (o.incoming e.1 e.2).property

/-- One vertex can carry infinitely many distinct loops. -/
def bouquet : Graph Unit Nat := ⟨fun _ => (), fun _ => ()⟩

theorem bouquet_unordered : IsEmpty bouquet.Ordering := by
  constructor
  intro o
  let f : Nat → Fin (o.arity ()) := fun n => (o.incoming ()).symm ⟨n,rfl⟩
  have inj : Function.Injective f := fun _ _ h =>
    congrArg Subtype.val ((o.incoming ()).symm.injective h)
  have := Finite.of_injective f inj
  exact not_finite Nat

end AffineGraph.Graph

namespace OperandPorts

/-- An infinite dependency chain with no cycle and no first executable vertex. -/
def descending : OperandPorts Nat := ⟨fun _ => 1, fun n _ => n+1⟩

theorem descending_acyclic : InterfacePaths.Acyclic descending.Depends := by
  have rev {a b} (h : descending.Depends a b) : b < a := by
    obtain ⟨_, rfl⟩ := h
    exact Nat.lt_succ_self _
  intro v h
  suffices v < v from Nat.lt_irrefl v this
  exact (show ∀ {x y}, Relation.TransGen descending.Depends x y → y < x from by
    intro x y p
    induction p with
    | single e => exact rev e
    | tail _ e ih => exact lt_trans (rev e) ih) h

theorem descending_not_wf : ¬ WellFounded descending.Depends := by
  intro wf
  exact wf.induction 0 (C := fun _ => False) fun n ih => ih (n+1) ⟨(0 : Fin 1),rfl⟩

/-- Each positive natural depends on its predecessor. -/
def ascending : OperandPorts Nat := ⟨fun n => if n = 0 then 0 else 1, fun n _ => n-1⟩

theorem ascending_wf : WellFounded ascending.Depends := by
  apply (measure fun n : Nat => n).wf.mono
  rintro _ n ⟨i,rfl⟩
  have hi : i.val < (if n = 0 then 0 else 1) := i.isLt
  split at hi <;> try omega
  change n-1 < n
  omega

theorem ascending_unbounded : IsEmpty ascending.Ranking := by
  constructor
  intro r
  have bound (n : Nat) : n ≤ (r.layer n).val := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have e : (r.layer n).val < (r.layer (n+1)).val :=
        r.increasing ⟨⟨0,by simp [ascending]⟩,rfl⟩
      omega
  exact Nat.not_le_of_lt (r.layer r.bound).isLt (bound _)

end OperandPorts
end Incidence
