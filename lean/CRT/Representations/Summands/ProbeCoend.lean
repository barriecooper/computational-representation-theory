module

public import CRT.Representations.Summands.ProbeDensity

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.DirectSum.Module

/-! # The balanced direct sum, with arbitrary probe index

A generator consists of a vector on a probe and an arrow from that probe into the target.
Moving a map between probes across this pair should not affect its value. Quotienting by
these differences encodes the compatibility needed for reconstruction.
-/

@[expose] public section
noncomputable section
namespace Incidence.Probes
open CategoryTheory CategoryTheory.Preadditive
universe u
variable {k : Type} [Field k] {C : Type u} [Category.{0} C] [Preadditive C] [Linear k C]
  {T J : Type} {P : T → C} {X Y Z : C}
open scoped DirectSum TensorProduct
variable [DecidableEq T] (P X) (F : Realization k C)
  {U : Type} [AddCommGroup U] [Module k U]

abbrev Piece (i : T) := (P i ⟶ X) ⊗[k] F.V (P i)
abbrev Raw := ⨁ i, Piece P X F i

def symbol (i : T) : (P i ⟶ X) →ₗ[k] F.V (P i) →ₗ[k] Raw P X F :=
  (TensorProduct.mk k _ _).compr₂ (DirectSum.lof k T (Piece P X F) i)

/-- Span the differences between acting on the vector and precomposing the incoming arrow.
Without these identifications one observation can have several independent formal
descriptions. -/
def relations : Submodule k (Raw P X F) := Submodule.span k
  {x | ∃ (i j : T) (a : P i ⟶ P j) (f : P j ⟶ X) (v : F.V (P i)),
    x = symbol P X F i (a ≫ f) v - symbol P X F j f (F.map a v)}

abbrev Coend := Raw P X F ⧸ relations P X F

def generators : Balanced P X F (Coend P X F) where
  pair i := (symbol P X F i).compr₂ (relations P X F).mkQ
  slide i j a f v := by
    change (relations P X F).mkQ _ = (relations P X F).mkQ _
    rw [← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨i,j,a,f,v,rfl⟩

variable {P X F}
def rawLift (b : Balanced P X F U) : Raw P X F →ₗ[k] U :=
  DirectSum.toModule k T U fun i => TensorProduct.lift (b.pair i)

theorem raw_apply (b : Balanced P X F U) (i : T) (f : P i ⟶ X) (v : F.V (P i)) :
    rawLift b (symbol P X F i f v) = b.pair i f v := by
  change rawLift b (DirectSum.lof k T (Piece P X F) i (f ⊗ₜ[k] v)) = _
  rw [rawLift,DirectSum.toModule_lof,TensorProduct.lift.tmul]

/-- Extend a balanced pairing to the quotient. The sliding identity is exactly what makes the
value independent of the chosen representative. -/
def descend (b : Balanced P X F U) : Coend P X F →ₗ[k] U :=
  (relations P X F).liftQ (rawLift b) (by
    unfold relations
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,a,f,v,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub,raw_apply,raw_apply,b.slide,sub_self])

theorem descend_apply (b : Balanced P X F U) (i : T) (f : P i ⟶ X) (v : F.V (P i)) :
    descend b ((generators P X F).pair i f v) = b.pair i f v := raw_apply b i f v

/-- To compare linear maps out of the coend it suffices to compare them on probe pairs. This
reduces identities about the quotient to checks before passing to classes. -/
theorem on_generators {g h : Coend P X F →ₗ[k] U}
    (eq : ∀ i f v, g ((generators P X F).pair i f v) =
      h ((generators P X F).pair i f v)) : g = h := by
  have a : g.comp (relations P X F).mkQ = h.comp (relations P X F).mkQ := by
    apply DirectSum.linearMap_ext
    intro i
    exact TensorProduct.ext' (eq i)
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (relations P X F).mkQ_surjective x
  exact DFunLike.congr_fun a z

end Incidence.Probes
