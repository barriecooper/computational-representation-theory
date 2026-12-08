module

public import CRT.Algebraic.Deformation.Replay
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial TrivSqZeroExt
open MELMultivariateFiltration

/-- The polynomial input derivative, evaluated at the supplied coordinate
values. The coefficient-direction differential is a separate map. -/
noncomputable def inputJacobian (x : Fin r → Polynomials s) (f : Polynomials r) :
    (Fin r → Polynomials s) →ₗ[ℂ] Polynomials s where
  toFun v := ∑ i, aeval x (pderiv i f) * v i
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by simp [smul_eq_C_mul, Finset.mul_sum, mul_left_comm]

theorem inputJet_fst (x v : Fin r → Polynomials s) (f : Polynomials r) :
    (aeval (fun i => liftValue (x i) (v i)) f).fst = aeval x f := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [aeval_C, aeval_C]; rfl
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => rw [map_mul, fst_mul, hf, aeval_X, map_mul, aeval_X]; rfl

theorem inputJet_snd (x v : Fin r → Polynomials s) (f : Polynomials r) :
    (aeval (fun i => liftValue (x i) (v i)) f).snd = inputJacobian x f v := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C]
    change 0 = inputJacobian x (C c) v
    simp [inputJacobian]
  | add f g hf hg =>
    change (aeval (fun i => liftValue (x i) (v i)) (f + g)).snd =
      ∑ i, aeval x (pderiv i (f + g)) * v i
    simp [hf, hg, inputJacobian, add_mul, Finset.sum_add_distrib]
  | mul_X f j hf =>
    change (aeval (fun i => liftValue (x i) (v i)) (f * X j)).snd =
      ∑ i, aeval x (pderiv i (f * X j)) * v i
    rw [map_mul, DualNumber.snd_mul, aeval_X, inputJet_fst, hf]
    simp only [liftValue, inputJacobian, LinearMap.coe_mk, AddHom.coe_mk, pderiv_mul,
      map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_mul]
    have h₁ : (∑ i : Fin r, aeval x f * aeval x (pderiv i (X j : Polynomials r)) * v i) =
        aeval x f * v j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        rw [pderiv_X_of_ne hij.symm, map_zero, mul_zero, zero_mul]
      · simp
    rw [h₁]
    change aeval x f * v j + (∑ i : Fin r, aeval x (pderiv i f) * v i * x j) = _
    rw [add_comm (aeval x f * v j)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Substitute moving inputs into a dual polynomial. The already-present
epsilon coefficient is evaluated only at the baseline inputs. -/
noncomputable def movingSubstitution (x v : Fin r → Polynomials s) :
    DualNumber (Polynomials r) →+* DualNumber (Polynomials s) where
  toFun z := liftValue (aeval x z.fst)
    ((aeval (fun i => liftValue (x i) (v i)) z.fst).snd + aeval x z.snd)
  map_zero' := by apply TrivSqZeroExt.ext <;> simp [liftValue]
  map_one' := by apply TrivSqZeroExt.ext <;> simp [liftValue]
  map_add' z w := by
    apply TrivSqZeroExt.ext
    · exact map_add (aeval x) _ _
    · change (aeval (fun i => liftValue (x i) (v i)) (z.fst + w.fst)).snd +
        aeval x (z.snd + w.snd) =
        ((aeval (fun i => liftValue (x i) (v i)) z.fst).snd + aeval x z.snd) +
          ((aeval (fun i => liftValue (x i) (v i)) w.fst).snd + aeval x w.snd)
      simp only [map_add, snd_add]
      abel
  map_mul' z w := by
    apply TrivSqZeroExt.ext
    · exact map_mul (aeval x) _ _
    · rw [DualNumber.snd_mul]
      change (aeval (fun i => liftValue (x i) (v i)) (z.fst * w.fst)).snd +
        aeval x (z.fst * w.snd + z.snd * w.fst) = _
      rw [map_mul, DualNumber.snd_mul, inputJet_fst, inputJet_fst]
      change _ = aeval x z.fst *
          ((aeval (fun i => liftValue (x i) (v i)) w.fst).snd + aeval x w.snd) +
        ((aeval (fun i => liftValue (x i) (v i)) z.fst).snd + aeval x z.snd) * aeval x w.fst
      simp only [map_add, map_mul]
      ring

theorem movingSubstitution_X (x v : Fin r → Polynomials s) (i : Fin r) :
    movingSubstitution x v (liftValue (X i) 0) = liftValue (x i) (v i) := by
  apply TrivSqZeroExt.ext
  · exact aeval_X x i
  · change (aeval (fun j => liftValue (x j) (v j)) (X i)).snd + aeval x 0 = v i
    rw [aeval_X, map_zero, add_zero]
    rfl

theorem movingSubstitution_scalar (x v : Fin r → Polynomials s) (a b : ℂ) :
    movingSubstitution x v (liftScalar a b) = liftScalar a b := by
  apply TrivSqZeroExt.ext
  · change aeval x (C a) = C a
    simp
  · change (aeval (fun i => liftValue (x i) (v i)) (C a)).snd + aeval x (C b) = C b
    rw [aeval_C, aeval_C]
    exact zero_add _

end Incidence.ProductWitnessTangent
