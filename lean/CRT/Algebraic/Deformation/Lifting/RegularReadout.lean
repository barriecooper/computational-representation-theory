module

public import CRT.Algebraic.Deformation.Lifting.CircleMarket

/-!
# Rotations and relabellings
Equal nth powers suffice for exact attainment. The proof computes the inverse
and its slot prices directly, independently of the order of the labels.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open Matrix Polynomial
open scoped ComplexConjugate
variable {n : ℕ} {z : Fin n → ℂ} {H L δ : ℝ} {E : (Fin n → ℂ) → Prop}

open ProductWitnessTangent ProjectiveProductPrograms
variable {r : ℝ}

/-- The inverse on any distinct regular list. -/
theorem regularEntry (hn : 2 ≤ n) (inj : Function.Injective z) (reg : Regular z)
    (hr : 0 < r) (circle : ∀ j, ‖z j‖ = r) (k j : Fin n) :
    (nodeMatrix z)⁻¹ k j = 1/((n:ℂ)*z j^k.val) := by
  let A : Matrix (Fin n) (Fin n) ℂ := fun l i => 1/((n:ℂ)*z i^l.val)
  have nz (i) : z i ≠ 0 := norm_pos_iff.mp (by rw [circle];exact hr)
  have np : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have eq : nodeMatrix z * A = 1 := by
    ext i t
    rw [Matrix.mul_apply,Matrix.one_apply]
    have w : ∑ l : Fin n, nodeMatrix z i l * A l t =
        (∑ l ∈ Finset.range n, (z i/z t)^l) / (n:ℂ) := by
      rw [← Fin.sum_univ_eq_sum_range,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro l _
      simp only [nodeMatrix,A,div_pow]
      field_simp [nz]
    rw [w]
    by_cases h : i = t
    · simp [h,div_self (nz t),np]
    have e := geom_sum_mul (z i/z t) n
    rw [div_pow,reg i t,div_self (pow_ne_zero _ (nz t)),sub_self] at e
    have u := (mul_eq_zero.mp e).resolve_right
      (sub_ne_zero.mpr (fun v => h (inj ((div_eq_one_iff_eq (nz t)).mp v))))
    rw [u,zero_div,ite_eq_right h]
  rw [Matrix.inv_eq_right_inv eq]

/-- The same coefficient height test holds for every rotation and ordering. -/
theorem regularSlots (hn : 2 ≤ n) {M : ℕ} (hm : 1 ≤ M)
    (inj : Function.Injective z) (reg : Regular z)
    (hr : 0 < r) (hu : r ≤ 1) (circle : ∀ j, ‖z j‖ = r) :
    slotHeight (placed z M).program ≤ M ↔ 1 ≤ n*(M:ℝ)^3*r^(n-1) := by
  refine ⟨nodeFloor hn hm inj hr hu circle,fun h => ?_⟩
  apply (nodeSlots hm (fun j => (circle j).trans_le hu)).mpr
  intro k j
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [regularEntry hn inj reg hr circle,norm_div,norm_one,norm_mul,norm_natCast,
    norm_pow,circle,div_le_iff₀ (by positivity),← mul_assoc,mul_comm ((M:ℝ)^3)]
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hr.le hu (by omega)) (by positivity))

/-- Equal nth powers attain the envelope for every noise set in the sandwich. -/
theorem regularDecision (hn : 2 ≤ n) (inj : Function.Injective z) (reg : Regular z)
    (hr : 0 < r) (hu : r ≤ 1) (circle : ∀ j, ‖z j‖ = r)
    (hp : 0 ≤ H) (hd : 0 ≤ δ) (noise : Noise E δ) :
    Possible z H E L ↔ envelope n H δ r ≤ L := by
  refine ⟨circleBound hn hr hu hp hd circle noise,fun l => ?_⟩
  let V := nodeMatrix z
  have d := (isUnit_iff_isUnit_det V).mp ((nodeUnit hn).mpr inj)
  refine ⟨(V⁻¹).mulVec,(bridge hn hp).mpr ?_⟩
  intro c h a e b k
  change ‖(V⁻¹ *ᵥ (V *ᵥ c + high z *ᵥ h + e)) k - c k‖ ≤ L
  rw [add_assoc,mulVec_add,mulVec_mulVec,nonsing_inv_mul V d,one_mulVec,
    Pi.add_apply,add_sub_cancel_left,mulVec_add,mulVec_mulVec,Pi.add_apply]
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have w : ‖(V⁻¹ *ᵥ e) k‖ ≤ δ/r^k.val := by
    unfold mulVec dotProduct
    apply (norm_sum_le _ _).trans
    simp only [V,regularEntry hn inj reg hr circle,norm_mul,norm_div,norm_one,
      norm_natCast,norm_pow,circle,← Finset.mul_sum]
    apply le_trans (mul_le_mul_of_nonneg_left (noise.outside e b) (by positivity))
    exact le_of_eq (by field_simp)
  have f : ((V⁻¹ * high z) *ᵥ h) k =
      ∑ i : Fin (n-1), z k^n * (if k.val = i.val then 1 else 0) * h i := by
    unfold mulVec dotProduct
    simp only [V,regularAlias hn inj reg k]
  apply le_trans (norm_add_le _ _)
  rw [f]
  apply le_trans _ l
  by_cases last : k.val = n-1
  · apply le_trans _ (le_max_right _ _)
    rw [Finset.sum_eq_zero (fun i _ => by rw [ite_eq_right (by omega),mul_zero,zero_mul]),
      norm_zero,zero_add,← last]
    exact w
  apply le_trans _ (le_max_left _ _)
  let j : Fin (n-1) := ⟨k.val,by omega⟩
  rw [Finset.sum_eq_single j,ite_eq_left (show k.val = j.val from rfl),mul_one,norm_mul,
    norm_pow,circle]
  · rw [mul_comm H]
    exact add_le_add (mul_le_mul_of_nonneg_left (a j) (by positivity))
      (w.trans (div_le_div_of_nonneg_left hd (by positivity)
        (pow_le_pow_of_le_one hr.le hu (by omega))))
  · intro i _ ne
    rw [ite_eq_right (fun e => ne (Fin.ext e.symm)),mul_zero,zero_mul]
  simp

end Incidence.BilinearTensor.Noisy
