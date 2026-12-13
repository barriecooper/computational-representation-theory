module

public import CRT.Algebraic.Deformation.Lifting.FourierCluster

@[expose] public section

namespace Incidence.BilinearTensor.Fourier

open ProductWitnessTangent ProjectiveProductPrograms Matrix Filter Topology
noncomputable section

variable {n : ℕ}


def readoutScale (hn : 2 ≤ n) (A V : Mat n) (r : ℝ) : Mat n :=
  diagonal (fun k : Fin n => (r:ℂ)^k.val) * V * diagonal (fun j => A j (first hn))

theorem scaled_inverse (hn : 2 ≤ n) (A V : Mat n) (r : ℝ)
    (hp : ∀ j, A j (first hn) ≠ 0) (hr : 0 < r) :
    (scaled hn A V r)⁻¹ = readoutScale hn A V⁻¹ r := by
  let C := diagonal (fun j => A j (first hn))
  let D := diagonal (fun k : Fin n => (r:ℂ)^k.val)
  have hc : IsUnit C.det := by
    unfold C
    rw [det_diagonal,isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hp j
  have hd : IsUnit D.det := by
    unfold D
    rw [det_diagonal,isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (by exact_mod_cast hr.ne')
  have dinv (v : Fin n → ℂ) (hv : ∀ i, v i ≠ 0) :
      (diagonal v)⁻¹ = diagonal (fun i => (v i)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [diagonal_mul_diagonal]
    simp [hv]
  have h : scaled hn A V r = C⁻¹ * (V * D⁻¹) := by
    ext i j
    unfold C D
    rw [dinv _ hp,dinv _ (fun _ => pow_ne_zero _ (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0)),
      diagonal_mul,mul_diagonal]
    simp only [scaled,div_eq_mul_inv]
    ring
  rw [h,Matrix.mul_inv_rev,Matrix.mul_inv_rev,nonsing_inv_nonsing_inv _ hc,
    nonsing_inv_nonsing_inv _ hd]
  rfl

namespace Optimal.Correction

variable {s : Optimal n} (c : s.Correction)

def rawRows (i) := scaled s.size (c.A i) (s.U i)⁻¹ (s.r i)

theorem raw_error (j k : Fin n) :
    ∀ᶠ i in atTop, ‖c.rawRows i j k - c.W i j k‖ ≤
      512*c.K*s.r i^(n-k.val) / c.pivot i j := by
  filter_upwards [c.valid,s.positive,s.large] with i hi hr hm
  have hm0 : 0 < s.M i := by linarith
  have hp := norm_pos_iff.mpr (hi.pivot j)
  rw [rawRows,W,scaled,scaled,← sub_div,← sub_div,norm_div,norm_div,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg hr.le,pivot]
  apply (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (hi.correction j k) (norm_nonneg _)) (by positivity)).trans_eq
  rw [← s.power,show s.r i ^ n = s.r i ^ (n-k.val) * s.r i ^ k.val by
    rw [← pow_add,Nat.sub_add_cancel k.isLt.le]]
  field_simp

namespace Cluster

variable {c} {φ : ℕ → ℕ} {z a : Fin n → ℂ} (h : c.Cluster φ z a)
include h

theorem raw_entry (j k : Fin n) :
    Tendsto (fun i => c.rawRows (φ i) j k) atTop (𝓝 (z j ^ k.val)) := by
  have ht := h.step.tendsto_atTop
  have hb := (((s.radius.comp ht).pow (n-k.val)).const_mul (512*c.K)).div
    (h.pivot_limit j) one_ne_zero
  rw [zero_pow (by omega : n-k.val ≠ 0),mul_zero,zero_div] at hb
  exact close_limit (h.entry j k) hb (ht.eventually (c.raw_error j k))

theorem rows :
    Tendsto (c.W ∘ φ) atTop (𝓝 (nodeMatrix z)) ∧
    Tendsto (c.rawRows ∘ φ) atTop (𝓝 (nodeMatrix z)) :=
  ⟨tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr (h.entry j),
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr (h.raw_entry j)⟩

theorem inverses :
    Tendsto (fun i => readoutScale s.size (c.A (φ i)) (s.U (φ i)) (s.r (φ i)))
      atTop (𝓝 (inverseNodes z)) ∧
    Tendsto (fun i => readoutScale s.size (c.A (φ i)) (c.A (φ i))⁻¹ (s.r (φ i)))
      atTop (𝓝 (inverseNodes z)) := by
  have hinv := h.rigidity.2.2.2.1
  have hd : (nodeMatrix z).det ≠ 0 := by
    have h1 := congrArg Matrix.det hinv
    rw [det_mul,det_one] at h1
    exact right_ne_zero_of_mul_eq_one h1
  have hc := continuousAt_matrix_inv (nodeMatrix z) (by
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hd)
  rw [← Matrix.inv_eq_left_inv hinv]
  have ht := h.step.tendsto_atTop
  constructor
  · apply (hc.tendsto.comp h.rows.2).congr'
    filter_upwards [ht.eventually c.valid,ht.eventually s.positive] with i hi hr
    simp only [Function.comp_apply,rawRows,scaled_inverse _ _ _ _ hi.pivot hr,
      nonsing_inv_nonsing_inv _ hi.rawUnit]
  · apply (hc.tendsto.comp h.rows.1).congr'
    filter_upwards [ht.eventually c.valid,ht.eventually s.positive] with i hi hr
    exact scaled_inverse _ _ _ _ hi.pivot hr

end Cluster
end Optimal.Correction
end
end Incidence.BilinearTensor.Fourier
