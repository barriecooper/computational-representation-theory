module

public import CRT.Algebraic.Deformation.Lifting.RegularPencil
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace Incidence.BilinearTensor

open Polynomial Matrix
noncomputable section

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (B : Matrix ι ι K)

abbrev pencilRelations := LinearMap.range B.charmatrix.mulVecLin

abbrev PencilCoker := (ι → K[X]) ⧸ pencilRelations B

/-- The class of a constant column. -/
def pencilConst : (ι → K) →ₗ[K] PencilCoker B where
  toFun v := (pencilRelations B).mkQ (fun i => C (v i))
  map_add' u v := by
    rw [← map_add]
    congr 1
    funext i
    simp
  map_smul' a v := by
    change _ = a • (pencilRelations B).mkQ _
    rw [← IsScalarTower.algebraMap_smul K[X] a ((pencilRelations B).mkQ _), ← map_smul]
    congr 1
    funext i
    simp [Polynomial.algebraMap_eq]

theorem pencilConst_X (v : ι → K) :
    (X : K[X]) • pencilConst B v = pencilConst B (B *ᵥ v) := by
  change X • (pencilRelations B).mkQ _ = (pencilRelations B).mkQ _
  rw [← map_smul,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  refine ⟨fun i => C (v i), ?_⟩
  ext i
  simp [mulVec,dotProduct,charmatrix_apply,sub_mul,Finset.sum_sub_distrib,
    diagonal_apply,ite_mul]

theorem pencilConst_action (p : K[X]) (v : ι → K) :
    p • pencilConst B v = pencilConst B (aeval B p *ᵥ v) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,Algebra.algebraMap_eq_smul_one,smul_mulVec,one_mulVec,map_smul,
      ← IsScalarTower.algebraMap_smul K[X] a]
    rfl
  | add p q hp hq => rw [add_smul,hp,hq,map_add,add_mulVec,map_add]
  | monomial n a ih =>
    rw [pow_succ',← mul_assoc, mul_comm (C a) X,mul_assoc,mul_smul,ih,pencilConst_X,
      map_mul (aeval B) X,aeval_X,mulVec_mulVec]

def pencilEval (v : ι → K[X]) : ι → K :=
  ∑ j, (aeval B (v j)).col j

theorem pencilEval_smul (p : K[X]) (v : ι → K[X]) :
    pencilEval B (p • v) = aeval B p *ᵥ pencilEval B v := by
  unfold pencilEval
  rw [mulVec_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.smul_apply,smul_eq_mul,map_mul]
  rfl

theorem pencilEval_const (v : ι → K) : pencilEval B (fun i => C (v i)) = v := by
  funext i
  simp [pencilEval,Finset.sum_apply,col,Algebra.algebraMap_eq_smul_one,Matrix.one_apply]

theorem pencilEval_relation (v : ι → K[X]) : pencilEval B (B.charmatrix *ᵥ v) = 0 := by
  have h : B.charmatrix *ᵥ v = ∑ j, v j • B.charmatrix.col j := by
    funext i
    simp [mulVec,dotProduct,Finset.sum_apply,col,mul_comm]
  rw [h]
  have hadd (f : ι → ι → K[X]) :
      pencilEval B (∑ j, f j) = ∑ j, pencilEval B (f j) := by
    funext i
    simp [pencilEval,col,Finset.sum_apply,Matrix.sum_apply]
    exact Finset.sum_comm
  rw [hadd]
  apply Finset.sum_eq_zero
  intro j _
  rw [pencilEval_smul]
  have hz : pencilEval B (B.charmatrix.col j) = 0 := by
    funext i
    change (∑ k, (aeval B (B.charmatrix k j)).col k) i = 0
    rw [Finset.sum_apply]
    change ∑ k, (aeval B (B.charmatrix k j)) i k = 0
    simp only [charmatrix_apply,diagonal_apply,map_sub,apply_ite (aeval B),aeval_X,map_zero,aeval_C,
      Algebra.algebraMap_eq_smul_one,Matrix.sub_apply,Finset.sum_sub_distrib]
    simp [Matrix.one_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  rw [hz,mulVec_zero]

theorem pencil_remainder (v : ι → K[X]) :
    (pencilRelations B).mkQ v = pencilConst B (pencilEval B v) := by
  have hv : v = ∑ j, v j • (fun i => C ((Pi.single j (1 : K)) i)) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,apply_ite]
  conv_lhs => rw [hv,map_sum]
  unfold pencilEval
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  change v j • pencilConst B (Pi.single j 1) = _
  rw [pencilConst_action,mulVec_single]
  simp

/-- The inverse sends a polynomial column to the sum of its evaluated columns. -/
def pencilPresentation : (ι → K) ≃ₗ[K] PencilCoker B := by
  apply LinearEquiv.ofBijective (pencilConst B)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change Submodule.Quotient.mk (p := pencilRelations B) (fun i => C (v i)) = 0 at hv
    obtain ⟨w,hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hv
    rw [← pencilEval_const B v,← hw]
    exact pencilEval_relation B w
  · intro y
    obtain ⟨v,rfl⟩ := (pencilRelations B).mkQ_surjective y
    exact ⟨_,(pencil_remainder B v).symm⟩

theorem pencilPresentation_eval (v : ι → K[X]) :
    (pencilPresentation B).symm ((pencilRelations B).mkQ v) = pencilEval B v := by
  apply (pencilPresentation B).injective
  rw [LinearEquiv.apply_symm_apply]
  exact pencil_remainder B v

theorem pencil_annihilator (p : K[X]) :
    (∀ y : PencilCoker B, p • y = 0) ↔ aeval B p = 0 := by
  constructor
  · intro ha
    ext i j
    have he := ha (pencilConst B (Pi.single j 1))
    rw [pencilConst_action,← map_zero (pencilConst B)] at he
    have hz := (pencilPresentation B).injective he
    simpa [mulVec_single,col] using congrFun hz i
  · intro hz y
    obtain ⟨v,rfl⟩ := (pencilPresentation B).surjective y
    change p • pencilConst B v = 0
    rw [pencilConst_action,hz,zero_mulVec,map_zero]

end
end Incidence.BilinearTensor
