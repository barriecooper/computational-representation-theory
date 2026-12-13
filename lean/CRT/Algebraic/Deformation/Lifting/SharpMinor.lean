module

public import CRT.Algebraic.Deformation.Lifting.SharpSequential

@[expose] public section

namespace Incidence.BilinearTensor

open MvPolynomial ProductWitnessTangent MELMultivariateFiltration ProjectiveProductPrograms
open scoped Matrix
noncomputable section

private theorem wedge (x y u v : ℂ) (d : ℝ) (hd : 0 ≤ d)
    (h₁ : ‖x*y+y*x‖ ≤ d) (h₂ : ‖u*v+v*u‖ ≤ d) (h₃ : ‖x*v+y*u‖ ≤ d) :
    ‖x*v-y*u‖ ≤ 2*d := by
  have h := norm_sub_le ((x*v+y*u)^2) ((x*y+y*x)*(u*v+v*u))
  rw [show (x*v+y*u)^2 - (x*y+y*x)*(u*v+v*u) = (x*v-y*u)^2 by ring,
    norm_pow,norm_pow,norm_mul] at h
  nlinarith only [h,pow_le_pow_left₀ (norm_nonneg _) h₃ 2,
    mul_le_mul h₁ h₂ (norm_nonneg _) hd,sq_nonneg d,hd]

/-- Pure entries here are polarized. The mixed entries retain ordinary
coefficient normalization. Both pure wedges contribute one small factor. -/
theorem mixed_wedge_bound (F G : ι → ℂ) (x y u v : ι) (d : ℝ) (hd : 0 ≤ d)
    (H : Matrix ι ι ℂ) (he : ∀ i j, H i j = F i * G j + G i * F j)
    (h₁ : ‖H x x‖ ≤ d) (h₂ : ‖H y y‖ ≤ d) (h₃ : ‖H x y‖ ≤ d)
    (h₄ : ‖H u u‖ ≤ d) (h₅ : ‖H v v‖ ≤ d) (h₆ : ‖H u v‖ ≤ d) :
    ‖H x u * H y v - H x v * H y u‖ ≤ 4*d^2 := by
  simp only [he] at *
  rw [show (F x*G u+G x*F u)*(F y*G v+G y*F v) -
      (F x*G v+G x*F v)*(F y*G u+G y*F u) =
      (F x*G y-G x*F y)*(G u*F v-F u*G v) by ring,norm_mul,norm_sub_rev (G u*F v)]
  apply (mul_le_mul (wedge _ _ _ _ d hd h₁ h₂ h₃) (wedge _ _ _ _ d hd h₄ h₅ h₆)
    (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

theorem small_cross (x y u v : ℂ) (d B : ℝ) (hd : 0 ≤ d)
    (h₁ : ‖x*y+y*x‖ ≤ d) (h₂ : ‖u*v+v*u‖ ≤ d)
    (hx : ‖x*v‖ ≤ B) (hy : ‖y*u‖ ≤ B) : ‖x*v+y*u‖ ≤ B+d := by
  have he : ‖x*v‖ * ‖y*u‖ ≤ d*d := by
    have h := mul_le_mul h₁ h₂ (norm_nonneg _) hd
    rw [← norm_mul,show (x*y+y*x)*(u*v+v*u) = 4*((x*v)*(y*u)) by ring,
      norm_mul,norm_mul] at h
    norm_num at h
    simp only [norm_mul]
    linarith [sq_nonneg d]
  apply (norm_add_le _ _).trans
  by_cases h : ‖x*v‖ ≤ d
  · linarith
  have h' : ‖y*u‖ ≤ d := by
    by_contra! hh
    exact ((mul_le_mul_of_nonneg_left hh.le hd).trans_lt
      (mul_lt_mul_of_pos_right (lt_of_not_ge h) (hd.trans_lt hh))).not_ge he
  linarith

theorem observed_mixed_error (hn : 2 ≤ n) (p : TupleProgram (n+n) n (Fin n))
    (a : Fin n → ℂ) (i j : Fin n) :
    ‖truncatedWeight a (i.val+j.val) - observed p a (.inl i) (.inr j)‖ ≤
      (∑ k, ‖a k‖) * err p := by
  have he (k : Fin n) :
      ‖quadraticPolarization (truncatedOutput n k) (Fin.castAdd n i) (Fin.natAdd n j) -
        quadraticPolarization (p.output k) (Fin.castAdd n i) (Fin.natAdd n j)‖ ≤ err p := by
    have hne : Fin.castAdd n i ≠ Fin.natAdd n j := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd,Fin.val_natAdd] at this
      omega
    rw [quadraticPolarization_offDiagonal _ hne,quadraticPolarization_offDiagonal _ hne]
    have hbox : 2 ≤ 2^n := le_self_pow (by omega) (by omega)
    have h := dist_le_pi_dist (encodeTensor n (truncatedTensor n)) (coordinates p)
      (k,crossBox hbox i j)
    change dist ((truncatedOutput n k).coeff (boxExponent _))
      ((p.output k).coeff (boxExponent _)) ≤ err p at h
    rw [dist_eq_norm,boxExponent_crossBox] at h
    exact h
  change ‖truncatedDilation a (.inl i) (.inr j) - _‖ ≤ _
  rw [truncatedDilation_as_sum,Finset.sum_mul]
  simp only [observed,part,combination,map_sum,map_smul,Matrix.submatrix_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,← Finset.sum_sub_distrib,← mul_sub]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (he k) (norm_nonneg _)

end
end Incidence.BilinearTensor
