module

public import CRT.Representations.Diagrams.Closing
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.TensorProduct.Finite

/-! # Product observations separate the quotient

First span the one-wire dual using unary tests and partial applications of
the pairings. Tensor duality then produces any output functional at any
boundary. This argument uses finite dimension only for the dual step.
-/

@[expose] public section
noncomputable section
namespace Incidence.Diagrams
open scoped TensorProduct
open TensorProduct
variable {k S I J W U : Type} [Field k] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U] {a b c d : Port}
  {M : Model k S I J W} {N : Model k S I J U} {q : W →ₗ[k] U}

namespace Model

/-- All states are preparable, including entangled states by linear combination. -/
theorem prepare (p : Function.Surjective M.state) (a : Port) (x : (power k W a).V) :
    ∃ f : Term k S I J .unit a, M.run f 1 = x := by
  induction a with
  | unit =>
    refine ⟨.scale x .ident, ?_⟩
    exact mul_one (x : k)
  | wire =>
    obtain ⟨t,rfl⟩ := p x
    exact ⟨.put t,one_smul k _⟩
  | pair a b ha hb =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨f,rfl⟩ := hx
      obtain ⟨g,rfl⟩ := hy
      exact ⟨.add f g,rfl⟩
    | tmul x y =>
      obtain ⟨f,rfl⟩ := ha x
      obtain ⟨g,rfl⟩ := hb y
      exact ⟨.seq .pad (.par f g),rfl⟩

/-- Effect space actually implemented on a single wire. -/
def effects (M : Model k S I J W) : Submodule k (Module.Dual k W) where
  carrier := {l | ∃ f : Term k S I J .wire .unit, M.run f = l}
  zero_mem' := ⟨.zero,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨.add f g,rfl⟩
  smul_mem' := by
    rintro t _ ⟨f,rfl⟩
    exact ⟨.scale t f,rfl⟩

variable [FiniteDimensional k W]

/-- Zero common radical implies fullness of the actual one-wire tests. -/
theorem full (p : Function.Surjective M.state) (r : ∀ z ∈ M.rad, z = 0) :
    M.effects = ⊤ := by
  have e : M.effects.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    rw [Submodule.mem_dualCoannihilator] at hz
    apply r
    refine ⟨fun i w => ?_,fun j => hz _ ⟨.read j,rfl⟩⟩
    obtain ⟨t,rfl⟩ := p w
    rw [← probe_apply]
    exact hz _ ⟨probe i t,rfl⟩
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := M.effects), e]
  exact Submodule.dualAnnihilator_bot

private theorem finite (k W : Type) [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (a : Port) : FiniteDimensional k (power k W a).V := by
  induction a with
  | unit => exact inferInstanceAs (FiniteDimensional k k)
  | wire => exact inferInstanceAs (FiniteDimensional k W)
  | pair a b ha hb =>
    exact inferInstanceAs (FiniteDimensional k ((power k W a).V ⊗[k] (power k W b).V))

/-- Every dual vector on a tensor boundary has a closing implementation. -/
theorem observe (p : Function.Surjective M.state) (r : ∀ z ∈ M.rad, z = 0)
    (a : Port) (l : Module.Dual k (power k W a).V) :
    ∃ f : Term k S I J a .unit, M.run f = l := by
  induction a with
  | unit =>
    refine ⟨.scale (l 1) .ident, LinearMap.ext fun x => ?_⟩
    change l 1 * x = l x
    rw [mul_comm, ← smul_eq_mul, ← map_smul]
    exact congrArg l (mul_one (x : k))
  | wire =>
    have h : l ∈ M.effects := by rw [full p r]; exact Submodule.mem_top
    exact h
  | pair a b ha hb =>
    have := finite k W a
    have := finite k W b
    obtain ⟨t,rfl⟩ := (dualDistribEquiv k (power k W a).V (power k W b).V).surjective l
    induction t using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨f,hf⟩ := hx
      obtain ⟨g,hg⟩ := hy
      exact ⟨.add f g,by rw [Model.run, hf, hg, map_add]⟩
    | tmul x y =>
      obtain ⟨f,rfl⟩ := ha x
      obtain ⟨g,rfl⟩ := hb y
      refine ⟨.seq (.par f g) .drop, ?_⟩
      apply TensorProduct.ext
      apply LinearMap.ext
      intro u
      apply LinearMap.ext
      intro v
      exact mul_comm (M.run f u) (M.run g v)

end Model
end Incidence.Diagrams
