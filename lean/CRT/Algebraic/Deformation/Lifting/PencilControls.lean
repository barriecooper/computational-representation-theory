module

public import CRT.Algebraic.Deformation.Lifting.SharedFactors
import Mathlib.Algebra.MvPolynomial.Division

/-!
Two independent regular pencils separate the intrinsic flag, determinant square and cofactor
tests in combination. Both input flattenings have full rank.
-/

@[expose] public section

namespace Incidence.BilinearTensor

open MELMultivariateArithmetic
open ProductWitnessTangent ProjectiveProductPrograms Matrix MvPolynomial
noncomputable section

theorem square_control (T : Tensor 4 4 2)
    (ht : T ∈ closure (Set.range (@tensorOfOutput 4 4 2 2)))
    (b : Fin 2 → ℂ) (hb : (mixedContraction T b).det ≠ 0) :
    (∃ (h : Forms 2 2) (c : ℂ), c ≠ 0 ∧ ∀ a,
      (mixedContraction T a).det = c * (eval a h.val)^2) ∧
    ∀ a, (mixedContraction T a).det = 0 → (mixedContraction T a).adjugate = 0 := by
  let e : Fin 4 ≃ Double 2 := (finSumFinEquiv : Double 2 ≃ Fin (2+2)).symm
  let P := (1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix e.symm id
  let Q := (1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix id e.symm
  have he (a : Fin 2 → ℂ) : compressed P Q T a = reindex e e (mixedContraction T a) := by
    ext i j
    simp [compressed,P,Q,Matrix.mul_apply,Matrix.one_apply]
  have hd (a) : (compressed P Q T a).det = (mixedContraction T a).det := by
    rw [he,det_reindex_self]
  obtain ⟨h,c,_,_,hc,hs,ha⟩ := border_shared_factor P Q T ht b (by rwa [hd])
  refine ⟨⟨h,c,hc,fun a => (hd a).symm.trans (hs a)⟩,fun a hz => ?_⟩
  have hh : eval a h.val = 0 := eq_zero_of_pow_eq_zero (n := 2)
    ((mul_eq_zero.mp ((hs a).symm.trans ((hd a).trans hz))).resolve_left hc)
  ext i j
  obtain ⟨q,hq⟩ := ha (e i) (e j)
  simpa [he,adjugate_reindex,hh] using hq a

def splitPencil (s t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  diagonal ![s,s+t,t,t]

def jordanPencil (s t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![s,0,0,0; 0,s,0,0; 0,0,t,s; 0,0,0,t]

def pencilTensor (f : ℂ → ℂ → Matrix (Fin 4) (Fin 4) ℂ) : Tensor 4 4 2 :=
  ![fun i j => f 1 0 i j,fun i j => f 0 1 i j]

theorem split_contract (a : Fin 2 → ℂ) :
    mixedContraction (pencilTensor splitPencil) a = splitPencil (a 0) (a 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mixedContraction,pencilTensor,splitPencil,Fin.sum_univ_two,diagonal_apply]

theorem jordan_contract (a : Fin 2 → ℂ) :
    mixedContraction (pencilTensor jordanPencil) a = jordanPencil (a 0) (a 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mixedContraction,pencilTensor,jordanPencil,Fin.sum_univ_two]

theorem split_det (s t : ℂ) : (splitPencil s t).det = s*(s+t)*t^2 := by
  rw [splitPencil,det_diagonal]
  simp [Fin.prod_univ_succ]
  ring

theorem jordan_det (s t : ℂ) : (jordanPencil s t).det = (s*t)^2 := by
  rw [det_of_isUpperTriangular (by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [jordanPencil])]
  simp [Fin.prod_univ_succ,jordanPencil]
  ring

theorem jordan_minor (s t : ℂ) : (jordanPencil s t).adjugate 2 3 = -s^3 := by
  rw [adjugate_fin_succ_eq_det_submatrix,det_fin_three]
  norm_num [Fin.succAbove,jordanPencil]
  ring

theorem jordan_excluded :
    pencilTensor jordanPencil ∉ closure (Set.range (@tensorOfOutput 4 4 2 2)) := by
  intro h
  have ha := (square_control _ h ![1,1] (by simp [jordan_contract,jordan_det])).2
    ![1,0] (by simp [jordan_contract,jordan_det])
  have he := congrFun (congrFun ha 2) 3
  simp [jordan_contract,jordan_minor] at he

theorem split_nonsquare (h : MvPolynomial (Fin 2) ℂ) (c : ℂ) (hc : c ≠ 0)
    (he : ∀ a : Fin 2 → ℂ, a 0*(a 0+a 1)*a 1^2 = c*(eval a h)^2) : False := by
  have hp : (X 0 : MvPolynomial (Fin 2) ℂ)*((X 0+X 1)*X 1^2) = C c*h^2 := by
    apply MvPolynomial.funext
    intro a
    simpa [mul_assoc] using he a
  have hd : X 0 ∣ h^2 := by
    apply (prime_X (i := (0 : Fin 2)) (R := ℂ)).dvd_or_dvd (show X 0 ∣ C c * h^2 from ⟨_,hp.symm⟩) |>.resolve_left
    rintro ⟨p,hp'⟩
    exact hc (by simpa using congrArg (eval ![0,1]) hp')
  obtain ⟨q,hq⟩ := (prime_X (i := (0 : Fin 2)) (R := ℂ)).dvd_of_dvd_pow hd
  rw [hq] at hp
  have hh : ((X 0+X 1)*X 1^2 : MvPolynomial (Fin 2) ℂ) = C c*X 0*q^2 := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℂ) (0 : Fin 2))
    rw [hp]
    ring
  simpa using congrArg (eval ![0,1]) hh

theorem split_excluded :
    pencilTensor splitPencil ∉ closure (Set.range (@tensorOfOutput 4 4 2 2)) := by
  intro h
  obtain ⟨q,c,hc,he⟩ := (square_control _ h ![1,1] (by norm_num [split_contract,split_det])).1
  exact split_nonsquare q.val c hc (by simpa only [split_contract,split_det] using he)


private theorem control_flag (T : Tensor 4 4 2) (e : Equiv.Perm (Fin 2))
    (h : ∀ a, a (e 1) = 0 → (mixedContraction T a).rank ≤ 2) : IntrinsicFlag T 2 := by
  apply (flag_iff_intrinsic T 2).mp
  let v := EuclideanSpace.basisFun (Fin 2) ℂ
  refine ⟨v ∘ e,v.orthonormal.comp e e.injective,fun s hs a => ?_⟩
  interval_cases s
  · exact (rank_le_width _).trans (by decide)
  · apply h
    simp [flagCoefficients,v]
  · have hz : flagCoefficients (v ∘ e) 2 a = 0 := by
      ext
      simp [flagCoefficients]
    rw [hz]
    have he : mixedContraction T 0 = 0 := by ext; simp [mixedContraction]
    simp [he]

theorem split_flag : IntrinsicFlag (pencilTensor splitPencil) 2 := by
  apply control_flag _ (Equiv.refl _)
  intro a ha
  change a 1 = 0 at ha
  rw [split_contract,ha]
  let L : Matrix (Fin 4) (Fin 2) ℂ := !![1,0;0,1;0,0;0,0]
  let R : Matrix (Fin 2) (Fin 4) ℂ := !![a 0,0,0,0;0,a 0,0,0]
  have hh : splitPencil (a 0) 0 = L * R := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L,R,splitPencil]
  rw [hh]
  exact (rank_mul_le_left _ _).trans (rank_le_width _)

theorem jordan_flag : IntrinsicFlag (pencilTensor jordanPencil) 2 := by
  apply control_flag _ (Equiv.swap 0 1)
  intro a ha
  rw [Equiv.swap_apply_right] at ha
  rw [jordan_contract,ha]
  let L : Matrix (Fin 4) (Fin 2) ℂ := !![0,0;0,0;1,0;0,1]
  let R : Matrix (Fin 2) (Fin 4) ℂ := !![0,0,a 1,0;0,0,0,a 1]
  have hh : jordanPencil 0 (a 1) = L * R := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L,R,jordanPencil]
  rw [hh]
  exact (rank_mul_le_left _ _).trans (rank_le_width _)

def FullInputs (T : Tensor 4 4 2) :=
  (Matrix.of fun i (j : Fin 2 × Fin 4) => T j.1 i j.2).rank = 4 ∧
  (Matrix.of fun i (j : Fin 2 × Fin 4) => T j.1 j.2 i).rank = 4

theorem full_inputs (T : Tensor 4 4 2) (a : Fin 2 → ℂ)
    (h : (mixedContraction T a).det ≠ 0) : FullInputs T := by
  let B : Matrix (Fin 2 × Fin 4) (Fin 4) ℂ := fun j i => if j.2 = i then a j.1 else 0
  have aux (A : Matrix (Fin 4) (Fin 2 × Fin 4) ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ)
      (hm : M.det ≠ 0) (he : A*B = M) : A.rank = 4 := by
    have hh := rank_mul_le_left A B
    rw [he,rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hm))] at hh
    simpa using le_antisymm (rank_le_card_height A) hh
  constructor
  · apply aux _ _ h
    ext
    rw [Matrix.mul_apply]
    simp [B,Fintype.sum_prod_type,mixedContraction,mul_comm]
  · apply aux _ (mixedContraction T a)ᵀ (by rwa [det_transpose])
    ext
    rw [Matrix.mul_apply]
    simp [B,Fintype.sum_prod_type,mixedContraction,mul_comm]

theorem control_inputs : FullInputs (pencilTensor splitPencil) ∧
    FullInputs (pencilTensor jordanPencil) :=
  ⟨full_inputs _ ![1,1] (by norm_num [split_contract,split_det]),
    full_inputs _ ![1,1] (by simp [jordan_contract,jordan_det])⟩

theorem control_independent :
    Function.Injective (mixedContraction (pencilTensor splitPencil)) ∧
    Function.Injective (mixedContraction (pencilTensor jordanPencil)) := by
  constructor <;> intro a b h <;> funext i <;> fin_cases i
  · simpa [split_contract,splitPencil] using congrFun (congrFun h 0) 0
  · simpa [split_contract,splitPencil] using congrFun (congrFun h 3) 3
  · simpa [jordan_contract,jordanPencil] using congrFun (congrFun h 0) 0
  · simpa [jordan_contract,jordanPencil] using congrFun (congrFun h 3) 3
end
end Incidence.BilinearTensor
