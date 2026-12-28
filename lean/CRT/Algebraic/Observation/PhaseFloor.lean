module

public import CRT.Algebraic.Observation.PhaseRisk

/-!
# Which fixed experiments attain the noise floor?

At unit steps the correlation is the sum of the effective phases.
A small shared coefficient along its negative conjugate reduces energy.
-/

@[expose] public section
noncomputable section
namespace Incidence.Phase
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {x : I → ℂ} {S K r R : ℝ} {D : (I → ℂ) → ℂ}

/-- The cross term depends only on the phase sum. -/
theorem unitEnergy (unit : ∀ i, ‖x i‖ = 1) (d : ℂ) :
    energy x d = Fintype.card I * (1+‖d‖^2) + 2*((∑ i, x i)*d).re := by
  have row (i : I) : ‖x i*(1+x i*d)‖^2 = (1+‖d‖^2) + 2*(x i*d).re := by
    rw [norm_mul,unit,one_mul,Complex.sq_norm,Complex.normSq_add]
    simp [Complex.normSq_eq_norm_sq,unit]
  simp only [energy,row,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,← Finset.mul_sum,Finset.sum_mul,Complex.re_sum]
  ring

/-- A nonzero phase sum supplies one admissible improving perturbation. -/
theorem saving [Nonempty I] (hr : 0 < r) (hk : 0 < K)
    (unit : ∀ i, ‖x i‖ = 1) (bad : ∑ i, x i ≠ 0) :
    ∃ d, ‖d‖ ≤ K*r ∧ energy x d < Fintype.card I := by
  let u := ∑ i, x i
  let n : ℝ := Fintype.card I
  have np : 0 < n := by unfold n; positivity
  have up : 0 < ‖u‖ := norm_pos_iff.mpr bad
  let t := min (K*r/‖u‖) (1/n)
  have tp : 0 < t := by unfold t; positivity
  have tn : t*n ≤ 1 := (le_div_iff₀ np).mp (min_le_right _ _)
  refine ⟨-(t:ℂ)*conj u,?_,?_⟩
  · rw [norm_mul,norm_neg,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tp]
    exact (le_div_iff₀ up).mp (min_le_left _ _)
  rw [unitEnergy unit,norm_mul,norm_neg,Complex.norm_conj,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos tp]
  change n*(1+(t*‖u‖)^2) + 2*(u*(-(t:ℂ)*conj u)).re < n
  rw [mul_left_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]
  have h : 0 < t*‖u‖^2 := by positivity
  linarith [mul_le_mul_of_nonneg_right tn h.le]

/-- Nonzero correlation forces a strictly larger price for every decoder. -/
theorem correlated [Nonempty I] (hd : Safe x S K r D R) (hr : 0 < r)
    (hs : r < S) (hk : 0 < K) (unit : ∀ i, ‖x i‖ = 1)
    (bad : ∑ i, x i ≠ 0) : r < R := by
  obtain ⟨d,a,b⟩ := saving hr hk unit bad
  exact slack hd hr hs hk.le a b

/-- Phase demodulation followed by averaging. -/
def demod (x z : I → ℂ) := (∑ i, conj (x i)*z i) / (Fintype.card I : ℂ)

/-- The balanced row cancels even an independently chosen quadratic coefficient. -/
theorem balanced [Nonempty I] (unit : ∀ i, ‖x i‖ = 1) (zero : ∑ i, x i = 0)
    (hr : 0 ≤ r) : Safe x S K r (demod x) r := by
  intro c κ _ _ z hz
  have row (i : I) : conj (x i)*(gate (x i) c κ + z i) =
      c + x i*(κ*c^2) + conj (x i)*z i := by
    have h : x i*conj (x i) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,unit]; norm_num
    unfold gate
    linear_combination (c+x i*κ*c^2)*h
  have np : 0 < (Fintype.card I:ℝ) := by positivity
  have nz : (Fintype.card I:ℂ) ≠ 0 := by exact_mod_cast np.ne'
  unfold demod
  simp only [row,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,← Finset.sum_mul,zero,zero_mul,add_zero]
  rw [add_div,mul_div_cancel_left₀ _ nz,add_sub_cancel_left,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ np).mpr
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,Complex.norm_conj,unit,one_mul]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1:ℝ)) (fun i => ‖z i‖)
  simp at h
  apply le_of_sq_le_sq _ (by positivity)
  exact h.trans ((mul_le_mul_of_nonneg_left hz np.le).trans (by exact le_of_eq (by ring)))

/-- One shorter step leaves strict energy slack even without curvature. -/
theorem shorter (step : ∀ i, ‖x i‖ ≤ 1) {i : I} (lt : ‖x i‖ < 1) :
    energy x 0 < Fintype.card I := by
  have e : ∑ j, ‖x j‖^2 < ∑ _j : I, (1:ℝ)^2 :=
    Finset.sum_lt_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (step j) 2)
      ⟨i,Finset.mem_univ _,by nlinarith [norm_nonneg (x i)]⟩
  simpa [energy] using e

/-- Sharp list criterion, with no linearity assumption on the decoder. -/
theorem criterion [Nonempty I] (hr : 0 < r) (hs : r < S) (hk : 0 < K)
    (step : ∀ i, ‖x i‖ ≤ 1) :
    (∃ D, Safe x S K r D r) ↔ (∀ i, ‖x i‖ = 1) ∧ ∑ i, x i = 0 := by
  refine ⟨?_,fun ⟨u,z⟩ => ⟨_,balanced u z hr.le⟩⟩
  rintro ⟨D,hd⟩
  have unit : ∀ i, ‖x i‖ = 1 := by
    intro i
    by_contra h
    have lt := lt_of_le_of_ne (step i) h
    apply (lt_irrefl r)
    apply slack hd hr hs hk.le (d := 0) (by rw [norm_zero]; positivity)
    exact shorter step lt
  exact ⟨unit,Classical.byContradiction fun h => (lt_irrefl r) (correlated hd hr hs hk unit h)⟩

end Incidence.Phase
