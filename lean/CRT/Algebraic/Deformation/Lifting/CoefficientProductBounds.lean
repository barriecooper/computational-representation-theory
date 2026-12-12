module

public import CRT.Algebraic.Deformation.Lifting.QuadraticRank

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial ProjectiveProductPrograms

/-- Encode the product of two finite coefficient vectors in a common output box. -/
noncomputable def boxProduct (x : DegreeBox r a → ℂ) (y : DegreeBox r b → ℂ) :
    DegreeBox r c → ℂ :=
  coefficientsInBox (polynomialFromBox x * polynomialFromBox y)

theorem continuous_boxProduct :
    Continuous (fun p : (DegreeBox r a → ℂ) × (DegreeBox r b → ℂ) =>
      (boxProduct p.1 p.2 : DegreeBox r c → ℂ)) := by
  classical
  apply continuous_pi
  intro e
  simp only [boxProduct, coefficientsInBox, polynomialFromBox, Finset.sum_mul,
    Finset.mul_sum, monomial_mul_monomial, coeff_sum, coeff_monomial]
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  by_cases h : boxExponent j + boxExponent i = boxExponent e
  · simp only [ite_eq_left h]
    exact ((continuous_apply j).comp continuous_fst).mul
      ((continuous_apply i).comp continuous_snd)
  · simp only [ite_eq_right h]
    exact continuous_const

private theorem polynomialFromBox_totalDegree (x : DegreeBox r a → ℂ) :
    (polynomialFromBox x).totalDegree ≤ r * 2^a := by
  unfold polynomialFromBox
  apply totalDegree_finsetSum_le
  intro e _
  refine (totalDegree_monomial_le _ _).trans ?_
  change (boxExponent e).sum (fun _ n => n) ≤ _
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc
    ∑ i, boxExponent e i ≤ ∑ _ : Fin r, 2^a :=
      Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (e i).isLt
    _ = _ := by simp

private theorem boxProduct_ne_zero (h : r * 2^a + r * 2^b ≤ 2^c)
    {x : DegreeBox r a → ℂ} {y : DegreeBox r b → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (boxProduct x y : DegreeBox r c → ℂ) ≠ 0 := by
  have hpoly {d : ℕ} {z : DegreeBox r d → ℂ} (hz : z ≠ 0) :
      polynomialFromBox z ≠ 0 := by
    intro he
    apply hz
    funext e
    have hi := congrFun (coefficientsInBox_fromBox z) e
    rw [he] at hi
    exact hi.symm
  have hd := ((totalDegree_mul _ _).trans
    (add_le_add (polynomialFromBox_totalDegree x) (polynomialFromBox_totalDegree y))).trans h
  intro hz
  have he := polynomialFromBox_coefficientsInBox hd
  change polynomialFromBox (boxProduct x y : DegreeBox r c → ℂ) = _ at he
  rw [hz] at he
  have hzero : polynomialFromBox (0 : DegreeBox r c → ℂ) = 0 := by
    simp [polynomialFromBox]
  rw [hzero] at he
  exact mul_ne_zero (hpoly hx) (hpoly hy) he.symm

private theorem boxProduct_smul (u v : ℂ) (x : DegreeBox r a → ℂ) (y : DegreeBox r b → ℂ) :
    (boxProduct (u • x) (v • y) : DegreeBox r c → ℂ) = (u*v) • boxProduct x y := by
  have hs {d : ℕ} (z : ℂ) (w : DegreeBox r d → ℂ) :
      polynomialFromBox (z • w) = C z * polynomialFromBox w := by
    simp [polynomialFromBox, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, C_mul_monomial]
  funext e
  simp only [boxProduct, coefficientsInBox, hs, Pi.smul_apply, smul_eq_mul]
  rw [show (C u * polynomialFromBox x) * (C v * polynomialFromBox y) =
      C (u*v) * (polynomialFromBox x * polynomialFromBox y) by rw [map_mul]; ring,
    coeff_C_mul]

/-- The product coefficient norm is uniformly bounded below by the product
of the input norms when the output box retains every possible product. -/
theorem exists_boxProduct_norm_lower (r a b c : ℕ) (h : r * 2^a + r * 2^b ≤ 2^c) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (x : DegreeBox r a → ℂ) (y : DegreeBox r b → ℂ),
      κ * ‖x‖ * ‖y‖ ≤ ‖(boxProduct x y : DegreeBox r c → ℂ)‖ := by
  let S := Metric.sphere (0 : DegreeBox r a → ℂ) 1 ×ˢ
    Metric.sphere (0 : DegreeBox r b → ℂ) 1
  let f (p : (DegreeBox r a → ℂ) × (DegreeBox r b → ℂ)) :=
    ‖(boxProduct p.1 p.2 : DegreeBox r c → ℂ)‖
  have hS : IsCompact S := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hnon : S.Nonempty :=
    ⟨(fun _ => 1, fun _ => 1), by simp [S]⟩
  obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hnon continuous_boxProduct.norm.continuousOn
  have hpn : ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hp
  refine ⟨f p, norm_pos_iff.mpr (boxProduct_ne_zero h ?_ ?_), ?_⟩
  · exact norm_ne_zero_iff.mp (by simp [hpn.1])
  · exact norm_ne_zero_iff.mp (by simp [hpn.2])
  · intro x y
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    let u : ℂ := (‖x‖ : ℂ)⁻¹
    let v : ℂ := (‖y‖ : ℂ)⁻¹
    have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    have hu : ‖u‖ = ‖x‖⁻¹ := by simp [u]
    have hv : ‖v‖ = ‖y‖⁻¹ := by simp [v]
    have hmem : (u • x, v • y) ∈ S := by
      simp [S, norm_smul, hu, hv, hx', hy']
    have he : f p ≤ f (u • x, v • y) := hmin hmem
    change f p ≤ ‖(boxProduct (u • x) (v • y) : DegreeBox r c → ℂ)‖ at he
    rw [boxProduct_smul, norm_smul, norm_mul, hu, hv, ← mul_inv, ← div_eq_inv_mul] at he
    simpa [mul_assoc] using (le_div_iff₀ (mul_pos (norm_pos_iff.mpr hx)
      (norm_pos_iff.mpr hy))).mp he

end Incidence.ProductWitnessTangent
