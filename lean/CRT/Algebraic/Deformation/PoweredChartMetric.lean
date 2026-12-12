module

public import CRT.Algebraic.Deformation.Ramification
public import CRT.Algebraic.Deformation.Lifting.OrthogonalReconstruction
public import CRT.Algebraic.Deformation.Lifting.Framed
public import CRT.Algebraic.Geometry.Results.StableLaurent
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial Linearized WeightedChart

noncomputable section

abbrev ChartCoordinates := EuclideanSpace ℂ (Fin 2)

def transverseSlope (n : ℕ) (a : ℂ) : ℂ := (n : ℂ) * a^(n-1)

/-- Both rows of the derivative of the actual powered chart, with the
transverse coefficient and the direction coordinate kept distinct. -/
def metricDerivative (n : ℕ) (a : ℂ) : ChartCoordinates →ₗ[ℂ] ChartCoordinates where
  toFun x := WithLp.toLp 2 ![transverseSlope n a*x 0,x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by
    ext i
    fin_cases i
    · change _*(c*x 0) = c*(_*x 0)
      ring
    · rfl

theorem metricDerivative_inputJet (n : ℕ) (a b : ℂ) (v : ChartCoordinates) (i : Fin 2) :
    metricDerivative n a v i =
      eval ![a,b] (inputJacobian X (transverse n (X i)) (fun j => C (v j))) := by
  have h := transverse_inputJacobian n (fun j => C (v j))
  fin_cases i
  · change transverseSlope n a*v 0 =
      eval ![a,b] (inputJacobian X (transverse n (X 0)) (fun j => C (v j)))
    rw [h.1,map_mul,map_mul,map_pow,eval_X]
    simp [transverseSlope]
  · change v 1 = eval ![a,b] (inputJacobian X (transverse n (X 1)) (fun j => C (v j)))
    rw [h.2,eval_C]

theorem metricDerivative_energy (n : ℕ) (a : ℂ) (v : ChartCoordinates) :
    ‖metricDerivative n a v‖^2 = ‖transverseSlope n a‖^2 * ‖v 0‖^2 + ‖v 1‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, metricDerivative, mul_pow]

theorem metricDerivative_gap (n : ℕ) (a : ℂ) (v : ChartCoordinates) :
    min ‖transverseSlope n a‖ 1 * ‖v‖ ≤ ‖metricDerivative n a v‖ := by
  let d := min ‖transverseSlope n a‖ 1
  have hd : 0 ≤ d := le_min (norm_nonneg _) zero_le_one
  have d₀ : d ≤ ‖transverseSlope n a‖ := min_le_left _ _
  have d₁ : d ≤ 1 := min_le_right _ _
  have h₀ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd d₀ 2) (sq_nonneg ‖v 0‖)
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd d₁ 2) (sq_nonneg ‖v 1‖)
  have h : (d*‖v‖)^2 ≤ ‖metricDerivative n a v‖^2 := by
    rw [mul_pow,metricDerivative_energy,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,mul_add]
    norm_num at h₁
    exact add_le_add h₀ h₁
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _) h

theorem metricDerivative_exceptional_range {n : ℕ} (hn : 1 < n) (y : ChartCoordinates) :
    y ∈ (metricDerivative n 0).range ↔ y 0 = 0 := by
  have hz : transverseSlope n 0 = 0 := by simp [transverseSlope,show n-1 ≠ 0 by omega]
  constructor
  · rintro ⟨v,rfl⟩
    change transverseSlope n 0*v 0 = 0
    rw [hz,zero_mul]
  · intro h
    refine ⟨y,?_⟩
    ext i
    fin_cases i
    · change transverseSlope n 0*y 0 = y 0
      rw [hz,zero_mul,h]
    · rfl

theorem metricDerivative_generic_inverse {n : ℕ} (hn : 0 < n) {a : ℂ} (ha : a ≠ 0)
    (y : ChartCoordinates) :
    ∃! v : ChartCoordinates, metricDerivative n a v = y := by
  have hs : transverseSlope n a ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ ha)
  refine ⟨WithLp.toLp 2 ![y 0/transverseSlope n a,y 1],?_,?_⟩
  · ext i
    fin_cases i
    · change transverseSlope n a * (y 0/transverseSlope n a) = y 0
      field_simp
    · rfl
  · intro v h
    ext i
    fin_cases i
    · have he := congrArg (fun z : ChartCoordinates => z 0) h
      change transverseSlope n a*v 0 = y 0 at he
      change v 0 = y 0/transverseSlope n a
      exact (eq_div_iff hs).mpr (by rwa [mul_comm])
    · have he := congrArg (fun z : ChartCoordinates => z 1) h
      exact he

theorem transverse_unit_forcing {n : ℕ} (hn : 0 < n) {a : ℂ} (ha : a ≠ 0)
    (v : ChartCoordinates) (h : metricDerivative n a v = WithLp.toLp 2 ![1,0]) :
    ‖v‖ = ‖transverseSlope n a‖⁻¹ := by
  have hs : transverseSlope n a ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ ha)
  have h₀ := congrArg (fun z : ChartCoordinates => z 0) h
  have h₁ := congrArg (fun z : ChartCoordinates => z 1) h
  change transverseSlope n a*v 0 = 1 at h₀
  change v 1 = 0 at h₁
  have hv : v 0 = (transverseSlope n a)⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff hs).mpr (by rwa [mul_comm])
  have he : ‖v‖^2 = ‖(transverseSlope n a)⁻¹‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,hv,h₁,norm_zero]
    ring
  rw [← norm_inv]
  nlinarith [norm_nonneg v, norm_nonneg ((transverseSlope n a)⁻¹)]

/-- The polynomial residual is based at the actual chart output. -/
def basedChartResidual (n : ℕ) (a b : ℂ) (i : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  transverse n (X i) - C (eval ![a,b] (transverse n (X i)))

theorem basedChartResidual_consistent (n : ℕ) (a b : ℂ) (i : Fin 2) :
    eval ![a,b] (basedChartResidual n a b i) = 0 := by
  simp [basedChartResidual]

theorem basedChartResidual_jet (n : ℕ) (a b : ℂ) (v : ChartCoordinates) (i : Fin 2) :
    eval ![a,b] ((aeval (fun j => liftValue (X j) (C (v j)))
      (basedChartResidual n a b i)).snd) = metricDerivative n a v i := by
  rw [inputJet_snd,metricDerivative_inputJet n a b]
  unfold basedChartResidual
  simp [inputJacobian]

theorem ramified_based_zero_set {n : ℕ} (hn : 0 < n) (b x y : ℂ) :
    (∀ i, eval ![x,y] (basedChartResidual n 0 b i) = 0) ↔ x = 0 ∧ y = b := by
  have h₀ : eval ![x,y] (basedChartResidual n 0 b 0) = x^n := by
    simp [basedChartResidual,transverse,aeval_X,zero_pow hn.ne']
  have h₁ : eval ![x,y] (basedChartResidual n 0 b 1) = y-b := by
    simp [basedChartResidual,transverse,aeval_X]
  constructor
  · intro h
    exact ⟨(pow_eq_zero_iff hn.ne').mp (h₀.symm.trans (h 0)), sub_eq_zero.mp (h₁.symm.trans (h 1))⟩
  · rintro ⟨hx,hy⟩ i
    rw [hx,hy]
    exact basedChartResidual_consistent n 0 b i

theorem ramified_transverse_equation_direction {n : ℕ} (hn : 1 < n) :
    metricDerivative n 0 (WithLp.toLp 2 ![1,0]) = 0 := by
  ext i
  fin_cases i
  · change transverseSlope n 0*1 = 0
    simp [transverseSlope,show n-1 ≠ 0 by omega]
  · rfl


/-- The forcing is the specified chart output perturbation, and the
readout records that same output. -/
def chartMetricSystem (n : ℕ) (a : ℂ) :
    System ℂ ChartCoordinates ChartCoordinates ChartCoordinates ChartCoordinates :=
  ⟨metricDerivative n a,LinearMap.id,metricDerivative n a,0⟩

theorem chart_metric_attains_iff (n : ℕ) (a : ℂ) (p f : ChartCoordinates) :
    (chartMetricSystem n a).Attains p f ↔ p ∈ (metricDerivative n a).range ∧ f = p := by
  constructor
  · rintro ⟨⟨v,hv⟩,hf⟩
    change metricDerivative n a v = p at hv
    change metricDerivative n a v + 0 = f at hf
    rw [hv,add_zero] at hf
    exact ⟨⟨v,hv⟩,hf.symm⟩
  · rintro ⟨⟨v,hv⟩,hf⟩
    refine ⟨⟨v,hv⟩,?_⟩
    change metricDerivative n a v + 0 = f
    rw [hf]
    rw [hv,add_zero]

theorem reconstruct_exact_chart {n : ℕ} (hn : 0 < n) {a : ℂ} (ha : a ≠ 0) (p : ChartCoordinates) :
    metricDerivative n a (reconstruct (metricDerivative n a) p).val = p := by
  obtain ⟨v,hv,_⟩ := metricDerivative_generic_inverse hn ha p
  have hp : p ∈ (metricDerivative n a).range := ⟨v,hv⟩
  rw [reconstruct_image, Submodule.starProjection_eq_self_iff.mpr hp]

theorem exceptional_chart_residual {n : ℕ} (hn : 1 < n) :
    let p : ChartCoordinates := WithLp.toLp 2 ![1,0]
    ¬ (chartMetricSystem n 0).Attains p p ∧ (reconstruct (metricDerivative n 0) p).val = 0 := by
  intro p
  have hp : p 0 = 1 := rfl
  refine ⟨?_,?_⟩
  · intro h
    exact one_ne_zero (hp.symm.trans ((metricDerivative_exceptional_range hn p).mp
      ((chart_metric_attains_iff n 0 p p).mp h).1))
  · have ho : p ∈ (metricDerivative n 0).rangeᗮ := by
      apply ((metricDerivative n 0).range.mem_orthogonal _).mpr
      intro y hy
      have hy₀ := (metricDerivative_exceptional_range hn y).mp hy
      rw [PiLp.inner_apply,Fin.sum_univ_two]
      change inner ℂ (y 0) 1+inner ℂ (y 1) 0 = 0
      simp [hy₀]
    have hr := reconstruct_image (metricDerivative n 0) p
    rw [(Submodule.starProjection_apply_eq_zero_iff _).mpr ho] at hr
    have hh := ((metricDerivative n 0).ker.mem_orthogonal _).mp
      (reconstruct (metricDerivative n 0) p).property _ (LinearMap.mem_ker.mpr hr)
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp hh

open Filter in
theorem chart_inverse_escapes {n : ℕ} (hn : 1 < n) :
    let p : ChartCoordinates := WithLp.toLp 2 ![1,0]
    Tendsto (fun j : ℕ =>
      ‖reconstruct (metricDerivative n (StableRepresentation.parameter j : ℂ)) p‖) atTop atTop := by
  intro p
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he (j : ℕ) :
      ‖reconstruct (metricDerivative n (StableRepresentation.parameter j : ℂ)) p‖ =
        ((n : ℝ)⁻¹) * ((j : ℝ)+1)^(n-1) := by
    have hp : 0 < StableRepresentation.parameter j := by
      unfold StableRepresentation.parameter
      positivity
    have ha : (StableRepresentation.parameter j : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [show ‖reconstruct (metricDerivative n (StableRepresentation.parameter j : ℂ)) p‖ =
      ‖(reconstruct (metricDerivative n (StableRepresentation.parameter j : ℂ)) p).val‖ from rfl,
      transverse_unit_forcing (show 0 < n by omega) ha _
        (reconstruct_exact_chart (show 0 < n by omega) ha p)]
    have hj : ‖((j : ℂ)+1)‖ = (j : ℝ)+1 := by
      rw [show (j : ℂ)+1 = (((j : ℝ)+1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    simp [transverseSlope,StableRepresentation.parameter,inv_pow,hj,mul_comm]
  rw [funext he]
  have h : Tendsto (fun j : ℕ => (j : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  exact (h.atTop_pow₀ (show n-1 ≠ 0 by omega)).const_mul_atTop (inv_pos.mpr hn')


def directionAxis : ℂ →ₗ[ℂ] ChartCoordinates where
  toFun z := WithLp.toLp 2 ![0,z]
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' c z := by ext i; fin_cases i <;> simp

theorem directionAxis_range (y : ChartCoordinates) :
    y ∈ directionAxis.range ↔ y 0 = 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    rfl
  · intro h
    refine ⟨y 1,?_⟩
    ext i
    fin_cases i
    · exact h.symm
    · rfl

theorem chart_generic_rank {n : ℕ} (hn : 0 < n) {a : ℂ} (ha : a ≠ 0) :
    Module.finrank ℂ (metricDerivative n a).range = 2 := by
  have hs : Function.Surjective (metricDerivative n a) := by
    intro y
    obtain ⟨v,hv,_⟩ := metricDerivative_generic_inverse hn ha y
    exact ⟨v,hv⟩
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_euclideanSpace_fin]

theorem chart_exceptional_rank {n : ℕ} (hn : 1 < n) :
    Module.finrank ℂ (metricDerivative n 0).range = 1 := by
  have hr : (metricDerivative n 0).range = directionAxis.range := by
    ext x
    rw [metricDerivative_exceptional_range hn,directionAxis_range]
  have hi : Function.Injective directionAxis := by
    intro x y h
    exact congrArg (fun v : ChartCoordinates => v 1) h
  rw [hr,LinearMap.finrank_range_of_inj hi,Module.finrank_self]

theorem chart_exceptional_projection {n : ℕ} (hn : 1 < n) (y : ChartCoordinates) :
    (metricDerivative n 0).range.starProjection y = directionAxis (y 1) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (metricDerivative_exceptional_range hn _).mpr rfl
  · intro v hv
    have h := (metricDerivative_exceptional_range hn v).mp hv
    rw [PiLp.inner_apply,Fin.sum_univ_two]
    change inner ℂ (y 0-0) (v 0)+inner ℂ (y 1-y 1) (v 1) = 0
    simp [h]

theorem chart_generic_projection {n : ℕ} (hn : 0 < n) {a : ℂ} (ha : a ≠ 0) (y : ChartCoordinates) :
    (metricDerivative n a).range.starProjection y = y := by
  obtain ⟨x,hx,_⟩ := metricDerivative_generic_inverse hn ha y
  exact Submodule.starProjection_eq_self_iff.mpr (show y ∈ (metricDerivative n a).range from ⟨x,hx⟩)

open Filter in
theorem chart_projection_specialization {n : ℕ} (hn : 1 < n) :
    Tendsto (fun j : ℕ => (metricDerivative n (StableRepresentation.parameter j : ℂ)).range.starProjection)
      atTop (nhds (ContinuousLinearMap.id ℂ ChartCoordinates)) ∧
    (metricDerivative n 0).range.starProjection ≠ ContinuousLinearMap.id ℂ ChartCoordinates := by
  constructor
  · have h (j : ℕ) :
        (metricDerivative n (StableRepresentation.parameter j : ℂ)).range.starProjection =
          ContinuousLinearMap.id ℂ ChartCoordinates := by
      apply ContinuousLinearMap.ext
      intro y
      apply chart_generic_projection (show 0 < n by omega) _ y
      have h' : StableRepresentation.parameter j ≠ 0 := by
        unfold StableRepresentation.parameter
        exact inv_ne_zero (by positivity)
      exact_mod_cast h'
    rw [funext h]
    exact tendsto_const_nhds
  · intro h
    have he := congrArg (fun f : ChartCoordinates →L[ℂ] ChartCoordinates => f (WithLp.toLp 2 ![1,0])) h
    rw [chart_exceptional_projection hn] at he
    exact zero_ne_one (congrArg (fun x : ChartCoordinates => x 0) he)


end

end Incidence.ProductWitnessTangent
