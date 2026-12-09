module

public import CRT.Foundations.Presentations.Syntax
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

@[expose] public section

namespace Incidence.AffineGraph

abbrev F₂ := ZMod 2

/-- Ordered endpoints. Parallel edges and loops are distinct named occurrences. -/
structure Graph (V E : Type) where
  source : E → V
  target : E → V

abbrev C0 (V : Type) := V → F₂
abbrev C1 (E : Type) := E → F₂

def Graph.delta (G : Graph V E) : C0 V →ₗ[F₂] C1 E where
  toFun x e := x (G.target e) - x (G.source e)
  map_add' x y := by
    funext e
    change x (G.target e) + y (G.target e) - (x (G.source e) + y (G.source e)) =
      (x (G.target e) - x (G.source e)) + (y (G.target e) - y (G.source e))
    abel
  map_smul' k x := by
    funext e
    change k * x (G.target e) - k * x (G.source e) = k * _
    rw [mul_sub]

abbrev Graph.H1 (G : Graph V E) := C1 E ⧸ LinearMap.range G.delta

def Graph.classOf (G : Graph V E) : C1 E →ₗ[F₂] G.H1 :=
  (LinearMap.range G.delta).mkQ

abbrev Graph.Solution (G : Graph V E) (b : C1 E) := {x : C0 V // G.delta x = b}

theorem Graph.class_eq_zero_iff (G : Graph V E) (b : C1 E) :
    G.classOf b = 0 ↔ Nonempty (G.Solution b) := by
  rw [Graph.classOf, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨x, hx⟩ => ⟨⟨x, hx⟩⟩, fun ⟨⟨x, hx⟩⟩ => ⟨x, hx⟩⟩

theorem Graph.mem_kernel_iff (G : Graph V E) (x : C0 V) :
    x ∈ LinearMap.ker G.delta ↔ ∀ e, x (G.target e) = x (G.source e) := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h e => sub_eq_zero.mp (congrFun h e),
    fun h => funext fun e => sub_eq_zero.mpr (h e)⟩

/-- Translation by a chosen solution identifies the remaining freedom with the kernel. -/
def Graph.solutionEquivKernel (G : Graph V E) {b : C1 E} (x : G.Solution b) :
    G.Solution b ≃ LinearMap.ker G.delta where
  toFun y := ⟨y.val - x.val, by rw [LinearMap.mem_ker, map_sub, y.property, x.property, sub_self]⟩
  invFun d := ⟨d.val + x.val, by
    rw [map_add, LinearMap.mem_ker.mp d.property, zero_add, x.property]⟩
  left_inv y := Subtype.ext (sub_add_cancel _ _)
  right_inv d := Subtype.ext (add_sub_cancel_right _ _)

/-- The constraint label carries the prescribed edge difference. -/
def signature : Signature where
  VSort := Unit
  Label := F₂
  finiteSort := inferInstance
  finiteLabel := inferInstance
  arity _ := 2
  sort _ _ := ()

def Graph.endpoint (G : Graph V E) (e : E) (i : Fin 2) : V :=
  if i.val = 0 then G.source e else G.target e

def Graph.presentation (G : Graph V E) [Finite V] [Finite E] (b : C1 E) :
    Presentation signature where
  Vertex _ := V
  Occurrence r := {e : E // b e = r}
  port _ i e := G.endpoint e.val i
  finiteVertex _ := inferInstanceAs (Finite V)
  finiteOccurrence _ := inferInstance

def model : Model signature where
  Vertex _ := F₂
  Occurrence r := {p : Fin 2 → F₂ // p 1 - p 0 = r}
  port _ i p := p.val i

def Graph.solutionEquivAssignment (G : Graph V E) [Finite V] [Finite E] (b : C1 E) :
    G.Solution b ≃ Assignment (G.presentation b) model where
  toFun x :=
    { vertex := fun _ => x.val
      occurrence := fun r e => ⟨fun i => x.val (G.endpoint e.val i), by
        change x.val (G.target e.val) - x.val (G.source e.val) = r
        exact (congrFun x.property e.val).trans e.property⟩
      port := fun _ _ _ => rfl }
  invFun a := ⟨a.vertex (), by
    funext e
    let occ : (G.presentation b).Occurrence (b e) := ⟨e, rfl⟩
    have h := (a.occurrence (b e) occ).property
    change (fun (u v : F₂) => u - v) (a.vertex () (G.target e)) (a.vertex () (G.source e)) = b e
    exact (congrArg₂ (fun (x y : F₂) => x - y) (a.port (b e) (1 : Fin 2) occ) (a.port (b e) (0 : Fin 2) occ)).trans h⟩
  left_inv _ := rfl
  right_inv a := by
    apply Hom.ext_components
    · funext s
      cases s
      rfl
    · funext r e
      apply Subtype.ext
      exact funext (fun i => a.port r i e)

#print axioms Graph.class_eq_zero_iff
#print axioms Graph.solutionEquivAssignment

end Incidence.AffineGraph
