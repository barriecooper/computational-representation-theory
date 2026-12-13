module

public import CRT.Algebraic.Deformation.Lifting.FourierScale

@[expose] public section

namespace Incidence.BilinearTensor.Fourier

open ProductWitnessTangent ProjectiveProductPrograms Matrix Filter Topology
noncomputable section

variable {n : ℕ}


theorem close_limit {x y : ℕ → ℂ} {b : ℕ → ℝ} {z : ℂ}
    (hy : Tendsto y atTop (𝓝 z)) (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, ‖x i - y i‖ ≤ b i) : Tendsto x atTop (𝓝 z) := by
  have hx : Tendsto (fun i => x i - y i) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => norm_nonneg _) h
  simpa using hx.add hy

namespace Optimal.Correction

variable {s : Optimal n} (c : s.Correction)

def Z (i) := nodes s.size (c.A i) (s.r i)
def α (i) := weights s.size (s.U i) (c.A i) (s.M i)
def W (i) := scaled s.size (c.A i) (c.A i) (s.r i)
def pivot (i) (j : Fin n) := ‖c.A i j (first s.size)‖ / s.M i ^ 2

theorem envelope : ∀ᶠ i in atTop, ∀ j, ‖c.α i j‖ ≤ c.pivot i j ∧
    c.pivot i j ≤ cap n c.K (s.E i) (s.M i) := by
  filter_upwards [c.valid,s.large] with i h hm j
  have h0 : 0 < s.M i := by linarith
  refine ⟨?_,h.bound j⟩
  rw [α,weights,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg h0.le,pivot]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (h.rawBound _ _) (norm_nonneg _)) (by positivity)).trans_eq
  field_simp

structure Cluster (φ : ℕ → ℕ) (z a : Fin n → ℂ) : Prop where
  step : StrictMono φ
  node : Tendsto (c.Z ∘ φ) atTop (𝓝 z)
  weight : Tendsto (c.α ∘ φ) atTop (𝓝 a)

theorem extract : ∃ φ z a, c.Cluster φ z a := by
  let f := fun i => (c.Z i,c.α i)
  have hb : ∀ᶠ i in atTop, f i ∈ Metric.closedBall 0 2 := by
    filter_upwards [c.valid,c.envelope,(s.cap_limit c.K).eventually_lt_const (by norm_num : (1:ℝ)<2),
      (sharpFactor_limit n s.size s.error_limit).2.eventually_lt_const (by norm_num : (1:ℝ)<2)]
      with i h he hc hd
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,
      pi_norm_le_iff_of_nonneg (by norm_num),pi_norm_le_iff_of_nonneg (by norm_num)]
    refine ⟨fun j => ?_,fun j => ((he j).1.trans (he j).2).trans hc.le⟩
    by_contra! hh
    have hn := s.size
    exact (hh.trans_le (le_self_pow₀ (by linarith) (by omega : n ≠ 0))).not_ge
      ((h.disk j).trans hd.le)
  obtain ⟨⟨z,a⟩,_,φ,hφ,hf⟩ := (isCompact_closedBall _ _).tendsto_subseq' hb.frequently
  exact ⟨φ,z,a,hφ,hf.fst_nhds,hf.snd_nhds⟩

theorem moment_identity (i) (k : Fin n) (h : ∀ j, c.A i j (first s.size) ≠ 0) :
    ∑ j, c.α i j * c.W i j k =
      (s.U i * c.A i) (finalIndex s.size) k / ((s.M i:ℂ)^3 * (s.r i:ℂ)^k.val) := by
  rw [Matrix.mul_apply,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  unfold α W weights scaled
  rw [div_mul_div_comm,mul_assoc,mul_div_cancel₀ _ (h j)]

namespace Cluster
variable {c} {φ : ℕ → ℕ} {z a : Fin n → ℂ} (h : c.Cluster φ z a)
include h

theorem closed_disk (j) : ‖z j‖ ≤ 1 ∧ ‖a j‖ ≤ 1 := by
  have ht := h.step.tendsto_atTop
  have hz := (tendsto_pi_nhds.mp h.node j).norm.pow n
  have ha := (tendsto_pi_nhds.mp h.weight j).norm
  have hn := s.size
  constructor
  · have hp : ‖z j‖^n ≤ 1 := le_of_tendsto_of_tendsto hz
      ((sharpFactor_limit n hn s.error_limit).2.comp ht)
      ((ht.eventually c.valid).mono fun _ hi => hi.disk j)
    by_contra! hh
    exact (hh.trans_le (le_self_pow₀ hh.le (by omega : n ≠ 0))).not_ge hp
  · exact le_of_tendsto_of_tendsto ha ((s.cap_limit c.K).comp ht)
      ((ht.eventually c.envelope).mono fun _ hi => (hi j).1.trans (hi j).2)

theorem entry (j k : Fin n) : Tendsto (fun i => c.W (φ i) j k) atTop (𝓝 (z j ^ k.val)) := by
  have ht := h.step.tendsto_atTop
  have hb := ((s.radius.comp ht).pow (n-k.val)).const_mul (recurrenceCost n)
  rw [zero_pow (by omega : n-k.val ≠ 0),mul_zero] at hb
  exact close_limit ((tendsto_pi_nhds.mp h.node j).pow k.val) hb
    ((ht.eventually c.valid).mono fun _ hi => hi.approx j k)


theorem readout (j k) :
    Tendsto (fun i => (s.U (φ i) * c.A (φ i)) j k) atTop (𝓝 ((1 : Mat n) j k)) := by
  have ht := h.step.tendsto_atTop
  have hb := (s.cubic.comp ht).const_mul ((512:ℝ)*n*c.K)
  rw [mul_zero] at hb
  apply close_limit tendsto_const_nhds hb
  filter_upwards [ht.eventually c.valid] with i hi
  rw [norm_sub_rev]
  exact (hi.product j k).trans_eq (by simp only [Function.comp_apply]; ring)

/-- Scale all columns by the same denominator, leaving a vanishing power in
the numerator below the last degree. -/
theorem moments (k : Fin n) :
    ∑ j, a j * z j ^ k.val = if k.val = n-1 then (n:ℂ) else 0 := by
  have ht := h.step.tendsto_atTop
  have hl : Tendsto (fun i => ∑ j, c.α (φ i) j * c.W (φ i) j k)
      atTop (𝓝 (∑ j, a j * z j ^ k.val)) :=
    tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.mp h.weight j).mul (h.entry j k)
  have hs := Complex.continuous_ofReal.continuousAt.tendsto.comp (s.scale.comp ht)
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast s.npos.ne'
  have hd : ((↑((n:ℝ)⁻¹)):ℂ) ≠ 0 := by simp [hn]
  have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp (s.radius.comp ht)
  have hm := ((h.readout (finalIndex s.size) k).mul (hr.pow (n-1-k.val))).div hs hd
  have he : (1 : Mat n) (finalIndex s.size) k = if k.val = n-1 then 1 else 0 := by
    simp [Matrix.one_apply,Fin.ext_iff,finalIndex,eq_comm]
  rw [he] at hm
  have heq : (if k.val = n-1 then (1:ℂ) else 0) * (↑(0:ℝ):ℂ)^(n-1-k.val) /
      (↑((n:ℝ)⁻¹):ℂ) = if k.val = n-1 then (n:ℂ) else 0 := by
    split <;> simp_all only [Nat.sub_self,pow_zero,mul_one,zero_mul,zero_div,one_div,
      Complex.ofReal_inv,Complex.ofReal_natCast,inv_inv]
  rw [heq] at hm
  apply tendsto_nhds_unique hl
  apply hm.congr'
  filter_upwards [ht.eventually c.valid,ht.eventually s.positive,ht.eventually s.large]
    with i hi hr' hm'
  rw [c.moment_identity _ _ hi.pivot]
  simp only [Pi.div_apply,Function.comp_apply,Complex.ofReal_mul,Complex.ofReal_pow]
  have hr0 : (s.r (φ i):ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
  have hm0 : (s.M (φ i):ℂ) ≠ 0 := by exact_mod_cast (show 0 < s.M (φ i) by linarith).ne'
  rw [div_eq_div_iff (by positivity) (by positivity)]
  conv_rhs => rw [show n-1 = n-1-k.val+k.val by omega,pow_add]
  ring

theorem rigidity :
    (∀ j, ‖z j‖ = 1 ∧ ‖a j‖ = 1 ∧ a j * z j ^ (n-1) = 1) ∧
    Function.Injective z ∧ (∀ i j, z i ^ n = z j ^ n) ∧
    inverseNodes z * nodeMatrix z = 1 ∧ nodeMatrix z * inverseNodes z = 1 := by
  apply fourier_moment_rigidity s.size z a (fun j => (h.closed_disk j).1)
    (fun j => (h.closed_disk j).2)
  · intro k hk
    simpa only [ite_eq_right hk.ne] using h.moments ⟨k,by omega⟩
  · simpa only [finalIndex,ite_true] using h.moments (finalIndex s.size)

theorem pivot_limit (j) : Tendsto (fun i => c.pivot (φ i) j) atTop (𝓝 1) := by
  have ht := h.step.tendsto_atTop
  have ha := (tendsto_pi_nhds.mp h.weight j).norm
  rw [(h.rigidity.1 j).2.1] at ha
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ha ((s.cap_limit c.K).comp ht)
    ((ht.eventually c.envelope).mono fun _ hi => (hi j).1)
    ((ht.eventually c.envelope).mono fun _ hi => (hi j).2)

end Cluster
end Optimal.Correction
end
end Incidence.BilinearTensor.Fourier
