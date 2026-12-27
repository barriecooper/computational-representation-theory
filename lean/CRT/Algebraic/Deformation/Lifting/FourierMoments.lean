module

public import CRT.Algebraic.Deformation.Lifting.FourierBound

/-!
# Fourier moment rigidity
Use nodeMatrix for low monomial observations. The explicit inverseNodes
requires Fourier orthogonality, established here from pointwise saturation.
-/

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix
open scoped ComplexConjugate
noncomputable section

variable {n : ℕ}

/-- Vandermonde matrix with samples as rows and increasing powers as columns. -/
def nodeMatrix (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun j k => z j ^ k.val

/-- Candidate inverse on a unit circle with uniform weights. -/
def inverseNodes (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun k j => (z j)⁻¹ ^ k.val / n

private theorem disk_equality (f : Fin n → ℂ) (hf : ∀ j, ‖f j‖ ≤ 1)
    (hs : ∑ j, f j = (n : ℂ)) (j : Fin n) : f j = 1 := by
  have hr (i) : (f i).re ≤ 1 := (Complex.re_le_norm _).trans (hf i)
  have he : (f j).re = 1 := by
    by_contra! h
    have hlt := Finset.sum_lt_sum (s := Finset.univ) (f := fun i => (f i).re)
      (g := fun _ => (1 : ℝ)) (fun i _ => hr i) ⟨j,Finset.mem_univ _,lt_of_le_of_ne (hr j) h⟩
    rw [← Complex.re_sum,hs] at hlt
    simp at hlt
  have hi := (Complex.abs_re_eq_norm (z := f j)).mp
    (le_antisymm (Complex.abs_re_le_norm _) (by rw [he,abs_one]; exact hf j))
  exact Complex.ext he hi

private theorem unit_moments (hn : 2 ≤ n) (z a : Fin n → ℂ)
    (hz : ∀ j, ‖z j‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hs : ∑ j, a j * z j ^ (n-1) = (n:ℂ)) :
    ∀ j, ‖z j‖ = 1 ∧ ‖a j‖ = 1 ∧ a j * z j ^ (n-1) = 1 := by
  intro j
  have hb (i) : ‖a i * z i ^ (n-1)‖ ≤ 1 := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (ha i)).trans (pow_le_one₀ (norm_nonneg _) (hz i))
  have he := disk_equality _ hb hs j
  have ht := congrArg norm he
  rw [norm_mul,norm_pow,norm_one] at ht
  have hu : ‖z j‖ = 1 := by
    by_contra! h
    have hh := pow_lt_one₀ (norm_nonneg _) (lt_of_le_of_ne (hz j) h) (by omega : n-1 ≠ 0)
    exact (mul_le_of_le_one_left (by positivity) (ha j) |>.trans_lt hh).ne ht
  rw [hu,one_pow,mul_one] at ht
  exact ⟨hu,ht,he⟩

private theorem inverse_moments (z a : Fin n → ℂ)
    (hu : ∀ j, a j * z j ^ (n-1) = 1)
    (hm : ∀ k : ℕ, k < n-1 → ∑ j, a j * z j ^ k = 0)
    (d : ℕ) (hd : 0 < d) (hd' : d < n) : ∑ j, (z j)⁻¹ ^ d = 0 := by
  rw [← hm (n-1-d) (by omega)]
  apply Finset.sum_congr rfl
  intro j _
  have he : a j * z j ^ (n-1-d) * z j ^ d = 1 := by
    rw [mul_assoc,← pow_add,show n-1-d+d = n-1 by omega,hu]
  rw [inv_pow,← eq_inv_of_mul_eq_one_left he]

private theorem nodes_inverse (z : Fin n → ℂ) (hz : ∀ j, ‖z j‖ = 1)
    (hs : ∀ d : ℕ, 0 < d → d < n → ∑ j, (z j)⁻¹ ^ d = 0) :
    inverseNodes z * nodeMatrix z = 1 := by
  have hn (j) : z j ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hp (d : ℕ) (hd : 0 < d) (hd' : d < n) : ∑ j, z j ^ d = 0 := by
    have he := hs d hd hd'
    simp_rw [fun j => Complex.inv_eq_conj (hz j),← map_pow,← map_sum] at he
    exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp he
  ext i k
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [inverseNodes,nodeMatrix,div_mul_eq_mul_div,← Finset.sum_div]
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := i.isLt; omega)
  rcases lt_trichotomy i.val k.val with h|h|h
  · rw [ite_eq_right (by omega),← zero_div (n:ℂ),← hp (k.val-i.val) (by omega) (by omega)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [inv_pow,← div_eq_inv_mul, pow_sub₀ _ (hn j) h.le,div_eq_mul_inv]
  · obtain rfl := Fin.ext h
    simp [inv_pow,hn,hn']
  · rw [ite_eq_right (by omega),← zero_div (n:ℂ),← hs (i.val-k.val) (by omega) (by omega)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [inv_pow,inv_pow,pow_sub₀ _ (hn j) h.le,mul_inv,inv_inv]

/-- Rigidity of limiting moments, independently of how the bounded data arise.
Distinct nodes have the same nth power and the displayed Fourier inverse. -/
theorem fourier_moment_rigidity (hn : 2 ≤ n) (z a : Fin n → ℂ)
    (hz : ∀ j, ‖z j‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hm : ∀ k : ℕ, k < n-1 → ∑ j, a j * z j ^ k = 0)
    (hs : ∑ j, a j * z j ^ (n-1) = (n:ℂ)) :
    (∀ j, ‖z j‖ = 1 ∧ ‖a j‖ = 1 ∧ a j * z j ^ (n-1) = 1) ∧
    Function.Injective z ∧ (∀ i j, z i ^ n = z j ^ n) ∧
    inverseNodes z * nodeMatrix z = 1 ∧ nodeMatrix z * inverseNodes z = 1 := by
  have hu := unit_moments hn z a hz ha hs
  have hl := nodes_inverse z (fun j => (hu j).1)
    (inverse_moments z a (fun j => (hu j).2.2) hm)
  have hr := mul_eq_one_comm.mp hl
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hne (i) : z i ≠ 0 := norm_ne_zero_iff.mp (by rw [(hu i).1]; exact one_ne_zero)
  have ho (i j) (hij : i ≠ j) : ∑ k ∈ Finset.range n, (z i / z j) ^ k = 0 := by
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hr
    simp only [Matrix.mul_apply,nodeMatrix,inverseNodes,mul_div_assoc',
      ← Finset.sum_div,Matrix.one_apply,ite_eq_right hij,div_eq_zero_iff,hn',or_false] at he
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [div_eq_mul_inv,mul_pow] using he
  refine ⟨hu,?_,?_,hl,hr⟩
  · intro i j hij
    by_contra h
    have he := ho i j h
    rw [hij,div_self (hne j)] at he
    simp [hn'] at he
  · intro i j
    by_cases h : i = j
    · rw [h]
    have he := geom_sum_mul (z i / z j) n
    rw [ho i j h,zero_mul,div_pow] at he
    exact (div_eq_one_iff_eq (pow_ne_zero _ (hne j))).mp (sub_eq_zero.mp he.symm)

end
end Incidence.BilinearTensor
