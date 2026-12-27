module

public import CRT.Algebraic.Deformation.Lifting.NodeSlots
public import CRT.Algebraic.Deformation.Lifting.HiddenShift

/-!
# Equality in the last inverse row
Positive quadrature annihilates both signs of the first moments. Square
inversion forces every mass to be 1/n and every node to have the same nth power.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open Matrix Polynomial
open scoped ComplexConjugate
variable {n : ℕ} {z : Fin n → ℂ} {H L δ : ℝ} {E : (Fin n → ℂ) → Prop}
variable {r : ℝ}

/-- Equal nth powers characterise rotated regular polygons among distinct nonzero nodes. -/
def Regular (z : Fin n → ℂ) := ∀ i j, z i ^ n = z j ^ n

/-- Equality of the sum of moduli with a unit sum forces every summand real. -/
theorem realMass (p : Fin n → ℂ) (e : ∑ j, p j = 1) (b : ∑ j, ‖p j‖ ≤ 1)
    (j : Fin n) : conj (p j) = p j := by
  have h : (p j).re = ‖p j‖ := by
    by_contra ne
    have w := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => Complex.re_le_norm (p i))
      ⟨j,Finset.mem_univ _,lt_of_le_of_ne (Complex.re_le_norm _) ne⟩
    rw [← Complex.re_sum,e,Complex.one_re] at w
    exact w.not_ge b
  have t := (Complex.abs_re_eq_norm (z := p j)).mp (by rw [h,abs_norm])
  exact Complex.ext rfl (by simp [t])

/-- Weighted inverse moments force uniform weights, hence regular angles. -/
theorem quadrature (hr : 0 < r) (circle : ∀ j, ‖z j‖ = r)
    (p : Fin n → ℂ) (real : ∀ j, conj (p j) = p j) (one : ∑ j, p j = 1)
    (mom : ∀ d : ℕ, 0 < d → d < n → ∑ j, p j / z j^d = 0) :
    (∀ j, (n:ℂ)*p j = 1) ∧ Regular z := by
  have nz (j) : z j ≠ 0 := norm_pos_iff.mp (by rw [circle];exact hr)
  have pos (d : ℕ) (hd : 0 < d) (dn : d < n) : ∑ j, p j * z j^d = 0 := by
    have w := congrArg (fun t : ℂ => conj t * ((r:ℂ)^2)^d) (mom d hd dn)
    simp only [map_sum,map_div₀,map_pow,real,map_zero,zero_mul,Finset.sum_mul] at w
    apply Eq.trans _ w
    apply Finset.sum_congr rfl
    intro i _
    have e : z i * conj (z i) = (r:ℂ)^2 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,circle];push_cast;rfl
    rw [← e,mul_pow]
    have u : conj (z i) ≠ 0 := by simp [nz]
    field_simp
  let A : Matrix (Fin n) (Fin n) ℂ := fun k j => p j / z j^k.val
  have inv : A * nodeMatrix z = 1 := by
    ext k i
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [A,nodeMatrix]
    rcases lt_trichotomy k.val i.val with l|l|l
    · rw [ite_eq_right (by omega),← pos (i.val-k.val) (by omega) (by omega)]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_sub₀ _ (nz j) l.le]
      ring
    · obtain rfl := Fin.ext l
      simp [nz,one]
    rw [ite_eq_right (by omega),← mom (k.val-i.val) (by omega) (by omega)]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_sub₀ _ (nz j) l.le]
    field_simp [nz]
  have right := mul_eq_one_comm.mp inv
  have mass (j) : (n:ℂ)*p j = 1 := by
    have w := congrFun (congrFun right j) j
    rw [Matrix.mul_apply] at w
    simpa [nodeMatrix,A,← mul_div_assoc,nz,mul_comm] using w
  refine ⟨mass,?_⟩
  intro i j
  by_cases h : i = j
  · rw [h]
  have w := congrFun (congrFun right i) j
  rw [Matrix.mul_apply] at w
  simp only [nodeMatrix,A,Matrix.one_apply,ite_eq_right h] at w
  have u : p j ≠ 0 := by intro e;have := mass j;simp [e] at this
  have g : ∑ k ∈ Finset.range n, (z i / z j)^k = 0 := by
    apply (mul_eq_zero.mp (show (∑ k ∈ Finset.range n, (z i/z j)^k)*p j = 0 from ?_)).resolve_right u
    rw [← Fin.sum_univ_eq_sum_range,Finset.sum_mul]
    apply Eq.trans _ w
    apply Finset.sum_congr rfl
    intro k _
    rw [div_pow];ring
  have e := geom_sum_mul (z i/z j) n
  rw [g,zero_mul,div_pow] at e
  exact (div_eq_one_iff_eq (pow_ne_zero _ (nz j))).mp (sub_eq_zero.mp e.symm)

/-- Attaining the last noise floor forces a regular polygon, even with zero tail.
A ball is covered by its inscribed box, with the effective per-reading cap. -/
theorem lastRigid (hn : 2 ≤ n) (hr : 0 < r) (hp : 0 ≤ H) (hd : 0 < δ)
    (circle : ∀ j, ‖z j‖ = r) (noise : Noise E δ)
    (f : Possible z H E (δ/r^(n-1))) : Regular z := by
  have i := distinct hn hp (noise.inside 0 (fun _ => by simpa using hd.le)) f
  obtain ⟨F,t⟩ := f
  have g : Possible z H (Caps (fun _ => δ)) (δ/r^(n-1)) :=
    ⟨F,fun p a e b => t p a e (noise.inside e b)⟩
  let k : Fin n := ⟨n-1,by omega⟩
  let A := (nodeMatrix z)⁻¹
  let p := fun j => A k j * z j^(n-1)
  have one : ∑ j, p j = 1 := by simpa [p,A,k] using reproduce hn i k k
  have b : ∑ j, ‖p j‖ ≤ 1 := by
    have u := (nodeBox hn hp (fun _ => hd.le) i).mp g k
    have w : (∑ j, ‖A k j‖)*δ ≤ δ/r^(n-1) := by
      rw [Finset.sum_mul]
      exact le_trans (le_add_of_nonneg_left
        (Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) hp))) u
    simp only [p,norm_mul,norm_pow,circle,← Finset.sum_mul]
    rw [le_div_iff₀ (by positivity),mul_right_comm] at w
    exact (mul_le_mul_iff_left₀ hd).mp (by simpa using w)
  apply (quadrature hr circle p (realMass p one b) one ?_).2
  intro d hd' dn
  let l : Fin n := ⟨n-1-d,by omega⟩
  have e := reproduce hn i k l
  rw [ite_eq_right (show k ≠ l by simp [k,l];omega)] at e
  apply Eq.trans _ e
  apply Finset.sum_congr rfl
  intro j _
  have nz : z j ≠ 0 := norm_pos_iff.mp (by rw [circle];exact hr)
  change A k j * z j^(n-1)/z j^d = A k j * z j^(n-1-d)
  rw [pow_sub₀ _ nz (show d ≤ n-1 by omega),mul_div_assoc,div_eq_mul_inv]

end Incidence.BilinearTensor.Noisy
