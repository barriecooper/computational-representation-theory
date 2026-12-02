module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

@[expose] public section

namespace Incidence.PolynomialLift

open MvPolynomial
open scoped BigOperators Matrix

abbrev Poly (ι : Type*) := MvPolynomial ι ℂ
abbrev Base (m : ℕ) := Option (Fin m)
abbrev ReciprocalIndex (m : ℕ) := Base m ⊕ Unit
abbrev InverseIndex (m : ℕ) := Base m ⊕ (Fin m × Fin m)

variable {m : ℕ} {α : Type*}

noncomputable section

/-- The extra coordinates are independent of the base coordinates. -/
def embed : Poly (Base m) →ₐ[ℂ] Poly (Base m ⊕ α) := rename Sum.inl

abbrev Residual (m : ℕ) := Fin m → Poly (Base m)

def jacobian (F : Residual m) : Matrix (Fin m) (Fin m) (Poly (Base m)) :=
  fun i j => pderiv (some j) (F i)

def xPartial (F : Residual m) : Fin m → Poly (Base m) :=
  fun i => pderiv none (F i)

def determinant (F : Residual m) : Poly (Base m) := (jacobian F).det

/-- The derivation specified by the velocity at each coordinate generator. -/
def directional {ι : Type*} (U : ι → Poly ι) :
    Derivation ℂ (Poly ι) (Poly ι) := mkDerivation ℂ U

@[simp] theorem directional_X {ι : Type*} (U : ι → Poly ι) (i : ι) :
    directional U (X i) = U i := mkDerivation_X _ _ _

theorem directional_mul {ι : Type*} (U : ι → Poly ι) (p q : Poly ι) :
    directional U (p * q) = p * directional U q + q * directional U p :=
  (directional U).leibniz p q

theorem directional_eq_sum {ι : Type*} [Fintype ι] (U : ι → Poly ι) (p : Poly ι) :
    directional U p = ∑ i, U i * pderiv i p := by
  classical
  have h : directional U = ∑ i, U i • pderiv i := by
    apply derivation_ext
    intro i
    simp [pderiv_X, Pi.single_apply]
  rw [h]
  simp

/-- Differentiation of an embedded polynomial uses only the base velocities. -/
def baseDerivative (V : Fin m → Poly (Base m ⊕ α)) (p : Poly (Base m)) :
    Poly (Base m ⊕ α) :=
  embed (pderiv none p) + ∑ j, V j * embed (pderiv (some j) p)

def field (V : Fin m → Poly (Base m ⊕ α)) (W : α → Poly (Base m ⊕ α)) :
    Base m ⊕ α → Poly (Base m ⊕ α) :=
  Sum.elim (Option.elim · 1 V) W

theorem directional_embed [Fintype α] (V : Fin m → Poly (Base m ⊕ α))
    (W : α → Poly (Base m ⊕ α)) (p : Poly (Base m)) :
    directional (field V W) (embed p) = baseDerivative V p := by
  classical
  have outside (j : α) : pderiv (Sum.inr j) (embed p) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    obtain ⟨i, _, hi⟩ := mem_vars_rename Sum.inl p h
    cases hi
  rw [directional_eq_sum, Fintype.sum_sum_type, Fintype.sum_option]
  simp only [outside, mul_zero, Finset.sum_const_zero, add_zero]
  simp [field, baseDerivative, embed, pderiv_rename Sum.inl_injective]

def embeddedJacobian (F : Residual m) :
    Matrix (Fin m) (Fin m) (Poly (Base m ⊕ α)) :=
  (jacobian F).map embed

def embeddedXPartial (F : Residual m) (i : Fin m) : Poly (Base m ⊕ α) :=
  embed (xPartial F i)

theorem directional_residual [Fintype α] (F : Residual m)
    (V : Fin m → Poly (Base m ⊕ α)) (W : α → Poly (Base m ⊕ α)) (i : Fin m) :
    directional (field V W) (embed (F i)) =
      embeddedXPartial F i + (embeddedJacobian F *ᵥ V) i := by
  rw [directional_embed]
  simp [baseDerivative, embeddedJacobian, embeddedXPartial, jacobian, xPartial,
    Matrix.mulVec, dotProduct, mul_comm]

theorem card_reciprocalIndex : Fintype.card (ReciprocalIndex m) = m + 2 := by
  simp [ReciprocalIndex, Base, Fintype.card_option]

theorem card_inverseIndex : Fintype.card (InverseIndex m) = 1 + m + m ^ 2 := by
  simp [InverseIndex, Base, Fintype.card_option, pow_two, add_comm 1 m]

section Reciprocal

def reciprocal (m : ℕ) : Poly (ReciprocalIndex m) := X (.inr ())

def reciprocalVelocity (F : Residual m) : Fin m → Poly (ReciprocalIndex m) :=
  (-reciprocal m) • ((embeddedJacobian F).adjugate *ᵥ embeddedXPartial F)

def reciprocalSlope (F : Residual m) : Poly (ReciprocalIndex m) :=
  baseDerivative (reciprocalVelocity F) (determinant F)

def reciprocalField (F : Residual m) : ReciprocalIndex m → Poly (ReciprocalIndex m) :=
  field (reciprocalVelocity F) (fun _ => -(reciprocal m ^ 2) * reciprocalSlope F)

def reciprocalDefect (F : Residual m) : Poly (ReciprocalIndex m) :=
  reciprocal m * embed (determinant F) - 1

theorem directional_reciprocalDefect (F : Residual m) :
    directional (reciprocalField F) (reciprocalDefect F) =
      -reciprocal m * reciprocalSlope F * reciprocalDefect F := by
  unfold reciprocalDefect
  rw [map_sub, Derivation.map_one_eq_zero, sub_zero, directional_mul]
  rw [show directional (reciprocalField F) (embed (determinant F)) =
    reciprocalSlope F from directional_embed _ _ _]
  rw [show directional (reciprocalField F) (reciprocal m) =
    -(reciprocal m ^ 2) * reciprocalSlope F from directional_X _ _]
  ring

theorem directional_reciprocalResidual (F : Residual m) (i : Fin m) :
    directional (reciprocalField F) (embed (F i)) =
      -reciprocalDefect F * embeddedXPartial F i := by
  unfold reciprocalField
  rw [directional_residual, reciprocalVelocity, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hd : (embeddedJacobian (α := Unit) F).det = embed (determinant F) :=
    (RingHom.map_det (embed (α := Unit)).toRingHom (jacobian F)).symm
  rw [hd]
  simp only [Pi.smul_apply, smul_eq_mul, reciprocalDefect]
  ring

end Reciprocal

section Inverse

def inverseMatrix (m : ℕ) : Matrix (Fin m) (Fin m) (Poly (InverseIndex m)) :=
  fun i j => X (.inr (i, j))

def inverseVelocity (F : Residual m) : Fin m → Poly (InverseIndex m) :=
  -(inverseMatrix m *ᵥ embeddedXPartial F)

def inverseSlope (F : Residual m) : Matrix (Fin m) (Fin m) (Poly (InverseIndex m)) :=
  fun i j => baseDerivative (inverseVelocity F) (jacobian F i j)

def inverseField (F : Residual m) : InverseIndex m → Poly (InverseIndex m) :=
  field (inverseVelocity F)
    (fun ij => (-(inverseMatrix m * inverseSlope F * inverseMatrix m)) ij.1 ij.2)

def inverseDefect (F : Residual m) : Matrix (Fin m) (Fin m) (Poly (InverseIndex m)) :=
  inverseMatrix m * embeddedJacobian F - 1

private theorem directional_matrix_mul {ι : Type*} (U : ι → Poly ι)
    (A B : Matrix (Fin m) (Fin m) (Poly ι)) :
    (A * B).map (directional U) =
      A.map (directional U) * B + A * B.map (directional U) := by
  apply Matrix.ext
  intro i j
  simp [Matrix.mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]

theorem directional_inverseDefect (F : Residual m) :
    (inverseDefect F).map (directional (inverseField F)) =
      -(inverseMatrix m * inverseSlope F) * inverseDefect F := by
  let D := directional (inverseField F)
  have hB : (inverseMatrix m).map D = -(inverseMatrix m * inverseSlope F * inverseMatrix m) := by
    apply Matrix.ext
    intro i j
    exact directional_X _ _
  have hJ : (embeddedJacobian F).map D = inverseSlope F := by
    apply Matrix.ext
    intro i j
    exact directional_embed _ _ _
  have hI : (1 : Matrix (Fin m) (Fin m) (Poly (InverseIndex m))).map D = 0 := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j <;> simp [D, h, Derivation.map_one_eq_zero]
  change (inverseMatrix m * embeddedJacobian F - 1).map D = _
  have hsub : (inverseMatrix m * embeddedJacobian F - 1).map D =
      (inverseMatrix m * embeddedJacobian F).map D -
        (1 : Matrix (Fin m) (Fin m) (Poly (InverseIndex m))).map D := by
    apply Matrix.ext
    intro i j
    exact map_sub D _ _
  rw [hsub]
  rw [hI, sub_zero, directional_matrix_mul]
  change (inverseMatrix m).map D * embeddedJacobian F +
    inverseMatrix m * (embeddedJacobian F).map D = _
  rw [hB, hJ]
  rw [inverseDefect, neg_mul, mul_sub, mul_one, sub_neg_eq_add, neg_mul, Matrix.mul_assoc]

theorem directional_inverseResidual (F : Residual m) (i : Fin m) :
    directional (inverseField F) (embed (F i)) =
      ((1 - embeddedJacobian F * inverseMatrix m) *ᵥ embeddedXPartial F) i := by
  unfold inverseField
  rw [directional_residual, inverseVelocity, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec]
  simp [sub_eq_add_neg]

/-- The residual derivative vanishes on the evaluated left-inverse locus. -/
theorem eval_directional_inverseResidual (F : Residual m)
    (z : InverseIndex m → ℂ) (hz : (inverseDefect F).map (eval z) = 0) (i : Fin m) :
    eval z (directional (inverseField F) (embed (F i))) = 0 := by
  let e := eval z
  change e.mapMatrix (inverseDefect F) = 0 at hz
  rw [inverseDefect, map_sub, map_mul, map_one, sub_eq_zero] at hz
  have hright := mul_eq_one_comm.mp hz
  rw [directional_inverseResidual, RingHom.map_mulVec]
  change (e.mapMatrix (1 - embeddedJacobian F * inverseMatrix m) *ᵥ _) i = _
  rw [map_sub, map_one, map_mul, hright, sub_self, Matrix.zero_mulVec]
  rfl

end Inverse

end

end Incidence.PolynomialLift
