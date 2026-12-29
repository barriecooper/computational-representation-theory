module

public import CRT.Algebraic.Observation.KernelPlane

/-!
# Feasibility on a prescribed plane

`symmetricExtension` checks consistency even when one projection of the
frame has dependent columns. The right action of an invertible matrix
changes neither extension problem nor independence of the stacked frame.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Kernel
open Matrix
variable {m n d : ℕ}

private theorem splitImage (U : Rect m d) :
    ∃ R : Rect d m, U * R * U = U := by
  let L := U.mulVecLin
  obtain ⟨s,h⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨R,e⟩ := LinearMap.exists_extend s
  refine ⟨LinearMap.toMatrix' R,?_⟩
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec,← mulVec_mulVec,LinearMap.toMatrix'_mulVec]
  have a : R (L x) = s (L.rangeRestrict x) := LinearMap.congr_fun e (L.rangeRestrict x)
  change L (R (L x)) = L x
  rw [a]
  exact congrArg Subtype.val (LinearMap.congr_fun h (L.rangeRestrict x))

/-- A symmetric interpolation exists precisely when all relations among
the input columns persist and the transposed cross table is symmetric.
This uses algebraic transpose throughout, even over the complex numbers. -/
theorem symmetricExtension (U V : Rect m d) :
    (∃ A : Sq m, A.IsSymm ∧ A * U = V) ↔
    LinearMap.ker U.mulVecLin ≤ LinearMap.ker V.mulVecLin ∧
      (U.transpose * V).IsSymm := by
  constructor
  · rintro ⟨A,a,rfl⟩
    constructor
    · rw [mulVecLin_mul]
      exact LinearMap.ker_le_ker_comp _ _
    · change (U.transpose * (A * U)).transpose = _
      rw [transpose_mul,transpose_mul,transpose_transpose,a.eq,Matrix.mul_assoc]
  · rintro ⟨h,t⟩
    obtain ⟨R,r⟩ := splitImage U
    have v : V * R * U = V := by
      apply Matrix.mulVec_injective
      funext x
      have hx : (R * U) *ᵥ x - x ∈ LinearMap.ker U.mulVecLin := by
        rw [LinearMap.mem_ker,map_sub,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,
          ← Matrix.mul_assoc,r,sub_self]
      have hy := LinearMap.mem_ker.mp (h hx)
      rw [map_sub,sub_eq_zero] at hy
      rw [Matrix.mul_assoc,← mulVec_mulVec]
      exact hy
    have u : (V * R).transpose * U = R.transpose * (U.transpose * V) := by
      rw [transpose_mul,Matrix.mul_assoc,← t.eq,transpose_mul,transpose_transpose]
    let W := R.transpose * (U.transpose * V) * R
    have w : W.transpose = W := by
      unfold W
      rw [transpose_mul,transpose_mul,t.eq,transpose_transpose]
      simp only [Matrix.mul_assoc]
    refine ⟨V * R + (V * R).transpose - W,?_,?_⟩
    · change (_ - W).transpose = _
      rw [transpose_sub,transpose_add,transpose_transpose,w,add_comm]
    · have c : W * U = (V * R).transpose * U := by
        unfold W
        rw [u]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V, v]
      rw [Matrix.sub_mul,Matrix.add_mul,v,c,add_sub_cancel_right]

/-- Changing basis on the right leaves every admissible extension in
the same fibre, hence preserves every cost assigned to that extension. -/
theorem basisExtension (U V : Rect m d) (T : Sq d) (t : IsUnit T.det) (A : Sq m) :
    A * (U * T) = V * T ↔ A * U = V := by
  rw [← Matrix.mul_assoc]
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  have e := congrArg (fun M : Rect m d => M * T⁻¹) h
  simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ t,Matrix.mul_one] using e

/-- Column independence of the common frame is basis independent too. -/
theorem basisFrame (X : Rect m d) (Y : Rect n d) (T : Sq d) (t : IsUnit T.det) :
    Function.Injective (stack (X*T) (Y*T)).mulVec ↔
      Function.Injective (stack X Y).mulVec := by
  have e : stack (X*T) (Y*T) = stack X Y * T := by
    apply Matrix.ext
    rintro (i|i) j <;> rfl
  rw [e]
  constructor
  · intro h x y a
    have b : T⁻¹ *ᵥ x = T⁻¹ *ᵥ y := by
      apply h
      rw [mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ t,Matrix.mul_one]
      exact a
    simpa only [mulVec_mulVec,Matrix.mul_nonsing_inv _ t,one_mulVec]
      using congrArg T.mulVec b
  · intro h x y a
    rw [← mulVec_mulVec,← mulVec_mulVec] at a
    exact Matrix.mulVec_injective_of_isUnit (T.isUnit_iff_isUnit_det.mpr t) (h a)

end Incidence.Pure.Kernel
