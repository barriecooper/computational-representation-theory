module

public import CRT.Algebraic.Deformation.Lifting.FourierLimit

@[expose] public section

namespace Incidence.BilinearTensor.Fourier

open ProductWitnessTangent ProjectiveProductPrograms Matrix
noncomputable section

variable {n : ℕ} (hn : 2 ≤ n)

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev first : Fin n := ⟨0,by omega⟩
abbrev second : Fin n := ⟨1,by omega⟩
abbrev finalIndex : Fin n := ⟨n-1,by omega⟩

def scaled (A V : Mat n) (r : ℝ) : Mat n :=
  fun j k => V j k / A j (first hn) / (r:ℂ)^k.val

def nodes (A : Mat n) (r : ℝ) (j : Fin n) : ℂ :=
  A j (second hn) / A j (first hn) / r

def weights (U A : Mat n) (M : ℝ) (j : Fin n) : ℂ :=
  U (finalIndex hn) j * A j (first hn) / (M:ℂ)^3

def cap (n : ℕ) (K ε M : ℝ) := (1+256*n*(K*ε)*M)^2 / (1-4*n*ε)

private theorem row_scale (a : Fin n → ℂ) (ha : a ≠ 0) (ε r : ℝ)
    (hr : 0 < r) (he : r^n = ε)
    (hw : let w := (‖a‖ : ℂ)⁻¹ • a
          let z := w (second hn) / w (first hn)
          ‖w (first hn)‖ = 1 ∧ ‖z‖^n ≤ sharpFactor n ε * ε ∧
          ∀ j : Fin n, ‖w j - z^j.val * w (first hn)‖ ≤ recurrenceCost n * ε) :
    ‖a (first hn)‖ = ‖a‖ ∧
    ‖a (second hn) / a (first hn) / r‖^n ≤ sharpFactor n ε ∧
    ∀ k : Fin n, ‖a k / a (first hn) / (r:ℂ)^k.val -
      (a (second hn) / a (first hn) / r)^k.val‖ ≤ recurrenceCost n * r^(n-k.val) := by
  let w := (‖a‖ : ℂ)⁻¹ • a
  let z := w (second hn) / w (first hn)
  obtain ⟨hp,hz,hrec⟩ := hw
  have h0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hs (k) : a k / a (first hn) = w k / w (first hn) := by
    exact (mul_div_mul_left _ _ (inv_ne_zero (by exact_mod_cast h0.ne' : (‖a‖:ℂ) ≠ 0))).symm
  have hp' : ‖w (first hn)‖ = 1 := hp
  refine ⟨?_,?_,?_⟩
  · simp only [w,Pi.smul_apply,smul_eq_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg h0.le] at hp'
    field_simp at hp'
    exact hp'
  · rw [hs,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,div_pow,div_le_iff₀
      (pow_pos hr _),he]
    exact hz
  · intro k
    rw [hs,hs,div_pow,← sub_div,div_sub' (norm_ne_zero_iff.mp (by rw [hp']; exact one_ne_zero)),
      norm_div,norm_div,hp',div_one,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le,
      div_le_iff₀ (pow_pos hr _),mul_assoc,← pow_add,Nat.sub_add_cancel k.isLt.le,he]
    rw [mul_comm (w (first hn))]
    exact hrec k

structure Frame (U A : Mat n) (M K ε r : ℝ) : Prop where
  rawUnit : IsUnit U.det
  unit : IsUnit A.det
  pivot : ∀ j, A j (first hn) ≠ 0
  bound : ∀ j, ‖A j (first hn)‖ / M^2 ≤ cap n K ε M
  disk : ∀ j, ‖nodes hn A r j‖^n ≤ sharpFactor n ε
  approx : ∀ j k, ‖scaled hn A A r j k - nodes hn A r j ^ k.val‖ ≤ recurrenceCost n * r^(n-k.val)
  correction : ∀ j k, ‖U⁻¹ j k - A j k‖ ≤ 512*(K*ε)*M^2
  product : ∀ j k, ‖(1 : Mat n) j k - (U*A) j k‖ ≤ 512*n*(K*ε)*M^3
  rawBound : ∀ i j, ‖U i j‖ ≤ M

open MvPolynomial MELMultivariateFiltration in
def Realizes (p : TupleProgram (n+n) n (Fin n)) (A : Mat n) (M K : ℝ) : Prop :=
  ∀ j, ∃ f g : Polynomials (n+n),
    part p 2 (A j) = homogeneousComponent 1 f * homogeneousComponent 1 g ∧
    (∀ i, ‖linearPart f i‖ ≤ M + 256*n*(K*err p)*M^2) ∧
    (∀ i, ‖linearPart g i‖ ≤ M + 256*n*(K*err p)*M^2)

theorem finite_frame :
    ∃ K η : ℝ, 1 ≤ K ∧ 0 < η ∧
    ∀ (p : TupleProgram (n+n) n (Fin n)) (M : ℕ) (r : ℝ), slotHeight p ≤ M → 1 ≤ M →
      0 < r → r^n = err p → n*(K*err p)*M ≤ η → tailBound n (err p) < 1 →
      512*(n:ℝ)^2*(K*err p)*(M:ℝ)^3 ≤ 1/2 →
      ∃ A, Frame hn (raw p) A M K (err p) r ∧ Realizes p A M K := by
  obtain ⟨K,hK,h⟩ := measurement_cost n hn
  obtain ⟨η,hη,_,hp⟩ := truncatedHankel_leading_pivot n (by omega)
  refine ⟨K,min η (1/256),hK,by positivity,?_⟩
  intro p M r hs hm hr he ht hb hc
  let δ := K*err p
  have hε : 0 ≤ err p := dist_nonneg
  have hd : 0 ≤ δ := mul_nonneg (by linarith) hε
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hm0 : 0 < (M:ℝ) := by linarith
  have hd' : δ ≤ n*δ*M := (le_mul_of_one_le_left hd (by linarith : (1:ℝ) ≤ n)).trans
    (le_mul_of_one_le_right (by positivity) hm')
  have hδ := hd'.trans (ht.trans (min_le_right _ _))
  have he' := (h p).polar
  change 2*n*err p ≤ δ at he'
  have hu := raw_invertible hn p hs (by linarith)
  have hx (a : Fin n → ℂ) (ha : ‖a‖ = 1) (hr : (observed p a).rank ≤ 2) :
      1/2 ≤ ‖a (first hn)‖ := by
    apply hp a _ ha hr
    intro i j
    have hh := observed_error hn p a i j
    rw [ha,mul_one] at hh
    exact hh.trans (he'.trans (hd'.trans (ht.trans (min_le_left _ _))))
  choose f g a hq hf hg ha using corrected_gate hn hs hm (h p) hd (by linarith)
    (ht.trans (min_le_right _ _))
  let A : Mat n := Matrix.of a
  have hw (i j) : ‖raw p i j‖ ≤ (M:ℝ) :=
    (slotHeight_le_iff _ _).mp hs (.inr (i,registerSlot j))
  obtain ⟨hprod,hi,_⟩ := corrected_readout (raw p) A hu hw hd ha hc
  have hrow (j) : A j (first hn) ≠ 0 ∧ ‖A j (first hn)‖ / (M:ℝ)^2 ≤ cap n K (err p) M ∧
      ‖nodes hn A r j‖^n ≤ sharpFactor n (err p) ∧
      ∀ k, ‖scaled hn A A r j k - nodes hn A r j ^ k.val‖ ≤ recurrenceCost n * r^(n-k.val) := by
    have hne : a j ≠ 0 := by
      intro hz
      have h1 := congrArg (fun T : Mat n => T j j) (mul_nonsing_inv A hi)
      simp [Matrix.mul_apply,show ∀ i, A j i = 0 from fun i => congrFun hz i] at h1
    obtain ⟨hc',_,hprofile⟩ := gate_profile hn p hx (by linarith) hb (a j) (f j) (g j)
      (hq j) _ (hf j) (hg j) hne
    obtain ⟨hz,hdisk,happ⟩ := row_scale hn _ hne _ _ hr he hprofile
    refine ⟨norm_ne_zero_iff.mp (hz ▸ ?_),?_,hdisk,happ⟩
    · exact norm_ne_zero_iff.mpr hne
    · change ‖a j (first hn)‖ / _ ≤ _
      rw [hz,cap,div_le_div_iff₀ (by positivity) (by linarith)]
      linarith only [hc']
  exact ⟨A,⟨hu,hi,fun j => (hrow j).1,fun j => (hrow j).2.1,fun j => (hrow j).2.2.1,
    fun j => (hrow j).2.2.2,ha,hprod,hw⟩,fun j => ⟨f j,g j,hq j,hf j,hg j⟩⟩

end
end Incidence.BilinearTensor.Fourier
