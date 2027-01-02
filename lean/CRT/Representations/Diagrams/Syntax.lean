module

public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Typed diagrams with states, tests and arbitrary tensor boundaries

Keep parentheses and the unit visible. States are labelled separately from their
values, so we can evaluate the same term on either side of a quotient.
-/

@[expose] public section
noncomputable section
namespace Incidence.Diagrams
open scoped TensorProduct

/-- A boundary, including empty boundaries nested inside a tensor. -/
inductive Port
  | unit | wire | pair (a b : Port)

/-- Syntax before imposing equality of concrete arrows. -/
inductive Term (k S I J : Type) : Port → Port → Type
  | ident {a} : Term k S I J a a
  | zero {a b} : Term k S I J a b
  | add {a b} (f g : Term k S I J a b) : Term k S I J a b
  | scale {a b} (t : k) (f : Term k S I J a b) : Term k S I J a b
  | seq {a b c} (f : Term k S I J a b) (g : Term k S I J b c) : Term k S I J a c
  | par {a b c d} (f : Term k S I J a b) (g : Term k S I J c d) :
      Term k S I J (.pair a c) (.pair b d)
  | put (x : S) : Term k S I J .unit .wire
  | test (i : I) : Term k S I J (.pair .wire .wire) .unit
  | read (j : J) : Term k S I J .wire .unit
  | swap {a b} : Term k S I J (.pair a b) (.pair b a)
  | assoc {a b c} : Term k S I J (.pair (.pair a b) c) (.pair a (.pair b c))
  | back {a b c} : Term k S I J (.pair a (.pair b c)) (.pair (.pair a b) c)
  | drop {a} : Term k S I J (.pair .unit a) a
  | pad {a} : Term k S I J a (.pair .unit a)

/-- Bundling permits recursion on boundaries without choosing bases. -/
structure Fibre (k : Type) [CommRing k] where
  V : Type
  [group : AddCommGroup V]
  [module' : Module k V]

attribute [instance] Fibre.group Fibre.module'

variable {k S I J W U : Type} [CommRing k] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U] {a b c d : Port}

/-- Parenthesised tensor power, with zero wires interpreted by scalars. -/
@[reducible] def power (k W : Type) [CommRing k] [AddCommGroup W] [Module k W] :
    Port → Fibre k
  | .unit => ⟨k⟩
  | .wire => ⟨W⟩
  | .pair a b => ⟨(power k W a).V ⊗[k] (power k W b).V⟩

/-- A choice of generators. Symmetry is only required for the radical calculation. -/
structure Model (k S I J W : Type) [CommRing k] [AddCommGroup W] [Module k W] where
  state : S → W
  form : I → W →ₗ[k] W →ₗ[k] k
  unary : J → W →ₗ[k] k

/-- Evaluate a diagram as an actual linear map. -/
def Model.run (M : Model k S I J W) :
    {a b : Port} → Term k S I J a b → (power k W a).V →ₗ[k] (power k W b).V
  | _, _, .ident => LinearMap.id
  | _, _, .zero => 0
  | _, _, .add f g => M.run f + M.run g
  | _, _, .scale t f => t • M.run f
  | _, _, .seq f g => (M.run g).comp (M.run f)
  | _, _, .par f g => TensorProduct.map (M.run f) (M.run g)
  | _, _, .put x => LinearMap.toSpanSingleton k W (M.state x)
  | _, _, .test i => TensorProduct.lift (M.form i)
  | _, _, .read j => M.unary j
  | _, _, .swap => (TensorProduct.comm k _ _).toLinearMap
  | _, _, .assoc => (TensorProduct.assoc k _ _ _).toLinearMap
  | _, _, .back => (TensorProduct.assoc k _ _ _).symm.toLinearMap
  | _, _, .drop => (TensorProduct.lid k _).toLinearMap
  | _, _, .pad => (TensorProduct.lid k _).symm.toLinearMap

/-- Apply a wire map in every slot, with identity on scalars. -/
def wires (q : W →ₗ[k] U) : (a : Port) → (power k W a).V →ₗ[k] (power k U a).V
  | .unit => LinearMap.id
  | .wire => q
  | .pair a b => TensorProduct.map (wires q a) (wires q b)

/-- The three local tests for an interpretation change. -/
structure Respects (M : Model k S I J W) (N : Model k S I J U) (q : W →ₗ[k] U) : Prop where
  state : ∀ x, q (M.state x) = N.state x
  form : ∀ i x y, M.form i x y = N.form i (q x) (q y)
  unary : ∀ j x, M.unary j x = N.unary j (q x)

end Incidence.Diagrams
