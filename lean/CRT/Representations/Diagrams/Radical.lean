module

public import CRT.Representations.Diagrams.Descent

/-! # The coarsest permissible wire quotient

No field or finite-dimensionality assumption is needed to descend symmetric
pairings. Unary effects can cut down the permitted kernel.
-/

@[expose] public section
noncomputable section
namespace Incidence.Diagrams
open scoped TensorProduct
open TensorProduct
variable {k S I J W U : Type} [CommRing k] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U] {a b c d : Port}
  {M : Model k S I J W} {N : Model k S I J U} {q : W →ₗ[k] U}

namespace Model

/-- The common left radical, intersected with the kernels of all unary effects. -/
def rad (M : Model k S I J W) : Submodule k W where
  carrier := {z | (∀ i w, M.form i z w = 0) ∧ ∀ j, M.unary j z = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,ux⟩ ⟨hy,uy⟩
    exact ⟨fun i w => by simp [hx,hy], fun j => by simp [ux,uy]⟩
  smul_mem' := by
    rintro t x ⟨hx,ux⟩
    exact ⟨fun i w => by simp [hx], fun j => by simp [ux]⟩

/-- Symmetry lets us use the same radical in both slots. -/
def Symmetric (M : Model k S I J W) : Prop := ∀ i x y, M.form i x y = M.form i y x

/-- Every compatible wire map kills at most the common radical. -/
theorem necessary (h : Respects M N q) : LinearMap.ker q ≤ M.rad := by
  intro z hz
  change q z = 0 at hz
  exact ⟨fun i w => by rw [h.form, hz, map_zero, LinearMap.zero_apply],
    fun j => by rw [h.unary, hz, map_zero]⟩

variable (M) (r : Submodule k W) (s : M.Symmetric) (h : r ≤ M.rad)

/-- Descend a pairing in its two slots in succession. -/
def reducedForm (s : M.Symmetric) (h : r ≤ M.rad) (i : I) :
    W ⧸ r →ₗ[k] W ⧸ r →ₗ[k] k :=
  (r.liftQ (r.liftQ (M.form i)
    (fun _ hz => LinearMap.ext (fun y => (h hz).1 i y))).flip (by
      intro x hx
      apply LinearMap.ext
      intro y
      obtain ⟨z,rfl⟩ := r.mkQ_surjective y
      exact (s i z x).trans ((h hx).1 i z))).flip

/-- The quotient interpretation uses exactly the original labels. -/
def reduce (s : M.Symmetric) (h : r ≤ M.rad) : Model k S I J (W ⧸ r) where
  state x := r.mkQ (M.state x)
  form := M.reducedForm r s h
  unary j := r.liftQ (M.unary j) (fun _ hz => (h hz).2 j)

/-- Every such quotient respects all generators, hence all diagrams by `square`. -/
theorem respects (s : M.Symmetric) (h : r ≤ M.rad) :
    Respects M (M.reduce r s h) r.mkQ := ⟨fun _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩

/-- Exact descent criterion, also for an enlarged set of effects. -/
theorem descends (s : M.Symmetric) :
    (∃ N : Model k S I J (W ⧸ r), Respects M N r.mkQ) ↔ r ≤ M.rad := by
  constructor
  · rintro ⟨N,hN⟩
    simpa using necessary hN
  · exact fun hr => ⟨_,M.respects r s hr⟩

/-- Quotient by everything the supplied effects miss. -/
abbrev compression (s : M.Symmetric) := M.reduce M.rad s le_rfl

/-- The common radical disappears after compression. -/
theorem separated (s : M.Symmetric) (z : W ⧸ M.rad)
    (hz : z ∈ (M.compression s).rad) : z = 0 := by
  obtain ⟨x,rfl⟩ := M.rad.mkQ_surjective z
  exact (Submodule.Quotient.mk_eq_zero M.rad).mpr
    ⟨fun i y => hz.1 i (M.rad.mkQ y),hz.2⟩

end Model
end Incidence.Diagrams
