module

public import CRT.Algebraic.Deformation.Lifting.TruncatedMultiplication

@[expose] public section

namespace Incidence.BilinearTensor

open ProductWitnessTangent
open scoped Matrix

/-- Extend the truncated output weights by zero past the recorded length. -/
def truncatedWeight (a : Fin n → ℂ) (j : ℕ) : ℂ :=
  if h : j < n then a ⟨j,h⟩ else 0

/-- The mixed block of polarization for a contraction of the truncated tuple. -/
def truncatedHankel (a : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => truncatedWeight a (i.val+j.val)

theorem mixedContraction_truncated (a : Fin n → ℂ) :
    mixedContraction (truncatedTensor n) a = truncatedHankel a := by
  classical
  ext i j
  change (∑ k, a k * (if i.val+j.val = k.val then 1 else 0)) =
    truncatedWeight a (i.val+j.val)
  by_cases h : i.val+j.val < n
  · let k : Fin n := ⟨i.val+j.val,h⟩
    rw [truncatedWeight,dite_eq_left h,Finset.sum_eq_single k]
    · simp [k]
    · intro l _ hl
      have hh : i.val+j.val ≠ l.val := fun he => hl (Fin.ext he.symm)
      simp [hh]
    · simp
  · have hn (k : Fin n) : i.val+j.val ≠ k.val := by omega
    simp [truncatedWeight,h,hn]

/-- For an exact Hankel direction of rank at most one, the weight at
every positive index vanishes. -/
theorem truncatedHankel_rank_one_direction (a : Fin n → ℂ)
    (hr : (truncatedHankel a).rank ≤ 1) (i : Fin n) (hi : 0 < i.val) : a i = 0 := by
  classical
  by_contra hn
  let S := Finset.univ.filter fun j : Fin n => a j ≠ 0
  have hS : S.Nonempty := ⟨i, by simp [S, hn]⟩
  let j := S.max' hS
  have hj := Finset.mem_filter.mp (Finset.max'_mem S hS)
  have hij : i ≤ j := Finset.le_max' S i (by simp [S,hn])
  let z : Fin n := ⟨0,by omega⟩
  have htail : truncatedWeight a (j.val+j.val) = 0 := by
    by_cases hk : j.val+j.val < n
    · rw [truncatedWeight, dite_eq_left hk]
      by_contra ha
      have hmem : (⟨j.val+j.val,hk⟩ : Fin n) ∈ S := by simp [S,ha]
      have hle := Finset.le_max' S _ hmem
      change j.val+j.val ≤ j.val at hle
      change i.val ≤ j.val at hij
      omega
    · simp [truncatedWeight,hk]
  have hm := (rank_le_iff_minors_zero (truncatedHankel a) 1).mp hr ![z,j] ![z,j]
  have hdiag : (truncatedHankel a) j j = 0 := htail
  have hcross₁ : (truncatedHankel a) z j = a j := by simp [z,truncatedHankel,truncatedWeight,j.isLt]
  have hcross₂ : (truncatedHankel a) j z = a j := by simp [z,truncatedHankel,truncatedWeight,j.isLt]
  have hm' : (truncatedHankel a) z z * (truncatedHankel a) j j -
      (truncatedHankel a) z j * (truncatedHankel a) j z = 0 := by
    rw [Matrix.det_fin_two] at hm
    exact hm
  rw [hdiag,hcross₁,hcross₂,mul_zero,zero_sub,neg_eq_zero,mul_eq_zero,or_self] at hm'

  exact hj.2 hm'

/-- The polarization of a truncated output combination in left/right block order. -/
def truncatedDilation (a : Fin n → ℂ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 0 (truncatedHankel a) (truncatedHankel a)ᵀ 0

/-- A small perturbation of the full dilation to rank two controls every
anchored Hankel minor after multiplication by the leading weight. -/
theorem truncatedHankel_anchored_minors (a : Fin n → ℂ) (hn : 0 < n)
    (D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (ha : ‖a‖ ≤ 1) (hr : D.rank ≤ 2)
    (he : ∀ u v, ‖truncatedDilation a u v - D u v‖ ≤ δ) (i j : Fin n) :
    ‖a ⟨0,hn⟩‖ * ‖a ⟨0,hn⟩ * truncatedWeight a (i.val+j.val) - a j * a i‖ ≤
      72*δ := by
  let z : Fin n := ⟨0,hn⟩
  let rows : Fin 3 → Fin n ⊕ Fin n := ![Sum.inl z,Sum.inl i,Sum.inr z]
  let cols : Fin 3 → Fin n ⊕ Fin n := ![Sum.inr z,Sum.inr j,Sum.inl z]
  let A := truncatedDilation a
  have hweight (k : ℕ) : ‖truncatedWeight a k‖ ≤ 1 := by
    by_cases hk : k < n
    · rw [truncatedWeight, dite_eq_left hk]
      exact (norm_le_pi_norm a ⟨k,hk⟩).trans ha
    · simp [truncatedWeight,hk]
  have hA (u v : Fin n ⊕ Fin n) : ‖A u v‖ ≤ 1 := by
    cases u <;> cases v <;> first | exact hweight _ | norm_num [A,truncatedDilation]
  have hD (u v : Fin n ⊕ Fin n) : ‖D u v‖ ≤ 2 := by
    have hh := norm_sub_le (A u v) (A u v-D u v)
    rw [sub_sub_cancel] at hh
    linarith only [hh,hA u v,he u v,hδ₁]
  have hz := (rank_le_iff_minors_zero D 2).mp hr rows cols
  have hh := det_three_bound (B := 2) (by norm_num) hδ (A.submatrix rows cols)
    (D.submatrix rows cols) (fun u v => (hA (rows u) (cols v)).trans (by norm_num))
    (fun u v => hD (rows u) (cols v)) (fun u v => he (rows u) (cols v))
  have hdet : (A.submatrix rows cols).det =
      a z * (a z * truncatedWeight a (i.val+j.val) - a j * a i) := by
    have h00 : truncatedWeight a 0 = a z := by simp [truncatedWeight,hn,z]
    have hi' : truncatedWeight a i.val = a i := by simp [truncatedWeight,i.isLt]
    have hj' : truncatedWeight a j.val = a j := by simp [truncatedWeight,j.isLt]
    have hmat : A.submatrix rows cols = !![a z,a j,0; a i,truncatedWeight a (i.val+j.val),0;0,0,a z] := by
      ext u v
      fin_cases u <;> fin_cases v <;>
        simp [A,rows,cols,truncatedDilation,truncatedHankel,z,← h00,← hi',← hj']
    rw [hmat,Matrix.det_fin_three]
    simp
    ring

  rw [hz,sub_zero,hdet,norm_mul] at hh
  convert hh using 1; ring

private theorem approximate_geometric (f : ℕ → ℂ) (ratio : ℂ) (E : ℝ)
    (hratio : ‖ratio‖ ≤ 2) (hE : 0 ≤ E) (n : ℕ)
    (h : ∀ j < n, ‖f (j+1)-ratio*f j‖ ≤ E) :
    ∀ j ≤ n, ‖f j - ratio^j * f 0‖ ≤ (2^j : ℝ)*E - E := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hjn : j < n := by omega
    have hp : 0 ≤ (2^j : ℝ)*E-E := by
      have htwo : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
      nlinarith only [mul_nonneg (sub_nonneg.mpr htwo) hE]
    rw [show f (j+1)-ratio^(j+1)*f 0 = (f (j+1)-ratio*f j)+ratio*(f j-ratio^j*f 0) by rw [pow_succ]; ring]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ E + 2*((2^j : ℝ)*E-E) := by
        rw [norm_mul]
        exact add_le_add (h j hjn) (mul_le_mul hratio (ih hjn.le) (norm_nonneg _) (by norm_num))
      _ = _ := by rw [pow_succ]; ring

/-- Uniform recurrence up to and including the first zero-extended coefficient. -/
theorem truncatedHankel_recurrence (n : ℕ) (hn : 2 ≤ n)
    (a : Fin n → ℂ) (D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (ha : ‖a‖ ≤ 1)
    (h0 : 1/2 ≤ ‖a ⟨0,by omega⟩‖) (hr : D.rank ≤ 2)
    (he : ∀ u v, ‖truncatedDilation a u v-D u v‖ ≤ δ) :
    let ratio := a ⟨1,by omega⟩ / a ⟨0,by omega⟩
    ‖ratio‖^n ≤ 2^n*576*δ ∧
    ∀ j ≤ n, ‖truncatedWeight a j - ratio^j * truncatedWeight a 0‖ ≤
      (2^j : ℝ)*(288*δ) - 288*δ := by
  let K : ℝ := (2 : ℝ)^n*576
  let z : Fin n := ⟨0,by omega⟩
  let i : Fin n := ⟨1,by omega⟩
  let f := truncatedWeight a
  let ratio := a i / a z
  have hz : 0 < ‖a z‖ := by linarith
  have hnz : a z ≠ 0 := norm_pos_iff.mp hz
  have hza : ‖a z‖ ≤ 1 := (norm_le_pi_norm a z).trans ha
  have hf0 : f 0 = a z := by simp [f,truncatedWeight,z,show 0 < n by omega]
  have hfn : f n = 0 := by simp [f,truncatedWeight]
  have hratio : ‖ratio‖ ≤ 2 := by
    rw [show ratio = a i/a z from rfl, norm_div, div_le_iff₀ hz]
    linarith [(norm_le_pi_norm a i).trans ha]
  have hstep (j : ℕ) (hj : j < n) : ‖f (j+1)-ratio*f j‖ ≤ 288*δ := by
    let k : Fin n := ⟨j,hj⟩
    have hk : f j = a k := by simp [f,truncatedWeight,k,hj]
    have hh := truncatedHankel_anchored_minors a (show 0 < n by omega) D δ hδ hδ₁
      ha hr he i k
    change ‖a z‖ * ‖a z * f (1+j)-a k*a i‖ ≤ _ at hh
    rw [add_comm 1 j, ← hk, show a z * f (j+1)-f j*a i =
        a z*(f (j+1)-ratio*f j) by dsimp [ratio]; field_simp, norm_mul] at hh
    have hp := norm_nonneg (f (j+1)-ratio*f j)
    have hb : (1/2 : ℝ)*(1/2) * ‖f (j+1)-ratio*f j‖ ≤
        ‖a z‖*(‖a z‖*‖f (j+1)-ratio*f j‖) := by
      calc
        _ ≤ (‖a z‖*‖a z‖)*‖f (j+1)-ratio*f j‖ := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul h0 h0 (by norm_num) hz.le) hp
        _ = _ := by ring
    linarith only [hh,hb]
  have hrec := approximate_geometric f ratio (288*δ) hratio (by positivity) n hstep
  have hration : ‖ratio‖^n ≤ K*δ := by
    have hh := hrec n le_rfl
    rw [hfn,hf0,zero_sub,norm_neg,norm_mul,norm_pow] at hh
    have hb := mul_le_mul_of_nonneg_left h0 (pow_nonneg (norm_nonneg ratio) n)
    dsimp [K]
    linarith only [hh,hb,hδ]
  exact ⟨hration,hrec⟩

/-- With a normalized leading pivot, the truncated Hankel recurrence
yields the last-weight exponent. The constants depend only on length. -/
theorem truncatedHankel_last_weight_of_pivot (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Fin n → ℂ) (D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
      (δ : ℝ), 0 ≤ δ → δ ≤ 1 → ‖a‖ ≤ 1 →
      1/2 ≤ ‖a ⟨0,by omega⟩‖ → D.rank ≤ 2 →
      (∀ u v, ‖truncatedDilation a u v-D u v‖ ≤ δ) →
      ‖a ⟨n-1,by omega⟩‖ ≤ C*δ^((n-1 : ℝ)/n) := by
  let θ : ℝ := (n-1 : ℝ)/n
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ₁ : θ ≤ 1 := by
    dsimp [θ]
    rw [div_le_iff₀ (by positivity)]
    linarith
  let K : ℝ := (2 : ℝ)^n*576
  have hK : 0 < K := by positivity
  refine ⟨K^θ+K, by positivity, ?_⟩
  intro a D δ hδ hδ₁ ha h0 hr he
  let z : Fin n := ⟨0,by omega⟩
  let i : Fin n := ⟨1,by omega⟩
  let f := truncatedWeight a
  let ratio := a i / a z
  have hf0 : f 0 = a z := by simp [f,truncatedWeight,z,show 0 < n by omega]
  have hza : ‖a z‖ ≤ 1 := (norm_le_pi_norm a z).trans ha
  obtain ⟨hration,hrec⟩ := truncatedHankel_recurrence n hn a D δ hδ hδ₁ ha h0 hr he
  change ‖ratio‖^n ≤ K*δ at hration
  have hratiolast : ‖ratio‖^(n-1) ≤ K^θ*δ^θ := by
    have hh := Real.rpow_le_rpow (pow_nonneg (norm_nonneg ratio) n) hration hθ.le
    rw [← Real.rpow_natCast_mul (norm_nonneg ratio), Real.mul_rpow hK.le hδ] at hh
    have hmul : (n : ℝ) * θ = ((n-1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (show 1 ≤ n by omega)]
      dsimp [θ]
      push_cast
      field_simp
    rwa [hmul,Real.rpow_natCast] at hh
  have hδθ : δ ≤ δ^θ := by
    rcases hδ.eq_or_lt with rfl | hp
    · simp [hθ.ne']
    · simpa using Real.rpow_le_rpow_of_exponent_ge hp hδ₁ hθ₁
  have hlast := hrec (n-1) (by omega)
  have ht : (2 : ℝ)^(n-1) ≤ 2^n := pow_le_pow_right₀ (by norm_num) (by omega)
  have hm : (2 : ℝ)^(n-1)*(288*δ) - 288*δ ≤ K*δ^θ := by
    calc
      _ ≤ (2 : ℝ)^n*(288*δ) := by
        have hh := mul_le_mul_of_nonneg_right ht (show 0 ≤ 288*δ by positivity)
        linarith
      _ ≤ (2 : ℝ)^n*(576*δ^θ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [hδθ,hδ]
      _ = _ := by dsimp [K]; ring
  have hgeom : ‖ratio^(n-1)*f 0‖ ≤ K^θ*δ^θ := by
    rw [hf0,norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_left hza (pow_nonneg (norm_nonneg ratio) _)).trans
      (by simpa using hratiolast)
  have hh := norm_sub_le (f (n-1)-ratio^(n-1)*f 0) (-(ratio^(n-1)*f 0))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hh
  have hf : f (n-1) = a ⟨n-1,by omega⟩ := by
    simp [f,truncatedWeight,show n-1 < n by omega]
  rw [← hf]
  rw [add_mul]
  linarith only [hh,hlast,hm,hgeom]

private theorem continuous_truncatedDilation (n : ℕ) : Continuous (@truncatedDilation n) := by
  apply continuous_matrix
  intro u v
  have hh (k : ℕ) : Continuous (fun a : Fin n → ℂ => truncatedWeight a k) := by
    by_cases h : k < n
    · simpa only [truncatedWeight,dite_eq_left h] using
        (continuous_apply (⟨k,h⟩ : Fin n) : Continuous (fun a : Fin n → ℂ => a ⟨k,h⟩))
    · simpa only [truncatedWeight,dite_eq_right h] using
        (continuous_const : Continuous (fun _ : Fin n → ℂ => (0 : ℂ)))
  cases u <;> cases v <;> first | exact hh _ | exact continuous_const

private theorem truncatedDilation_has_minor (a : Fin n → ℂ) (i : Fin n) (hi : 0 < i.val)
    (hne : a i ≠ 0) :
    ∃ rows cols : Fin 3 → Fin n ⊕ Fin n, ((truncatedDilation a).submatrix rows cols).det ≠ 0 := by
  classical
  let S := Finset.univ.filter fun j : Fin n => a j ≠ 0
  have hS : S.Nonempty := ⟨i, by simp [S,hne]⟩
  let j := S.max' hS
  have hj := Finset.mem_filter.mp (Finset.max'_mem S hS)
  have hij : i.val ≤ j.val := Finset.le_max' S i (by simp [S,hne])
  let z : Fin n := ⟨0,by omega⟩
  let rows : Fin 3 → Fin n ⊕ Fin n := ![Sum.inl z,Sum.inl j,Sum.inr z]
  let cols : Fin 3 → Fin n ⊕ Fin n := ![Sum.inr z,Sum.inr j,Sum.inl j]
  have htail : truncatedWeight a (j.val+j.val) = 0 := by
    by_cases hk : j.val+j.val < n
    · rw [truncatedWeight,dite_eq_left hk]
      by_contra ha
      have hmem : (⟨j.val+j.val,hk⟩ : Fin n) ∈ S := by simp [S,ha]
      have hle : j.val+j.val ≤ j.val := Finset.le_max' S _ hmem
      omega
    · simp [truncatedWeight,hk]
  refine ⟨rows,cols,?_⟩
  have h00 : truncatedWeight a 0 = a z := by simp [truncatedWeight,z,show 0 < n by omega]
  have hj' : truncatedWeight a j.val = a j := by simp [truncatedWeight,j.isLt]
  have hm : (truncatedDilation a).submatrix rows cols = !![a z,a j,0;a j,0,0;0,0,a j] := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      simp [rows,cols,truncatedDilation,truncatedHankel,z,htail,← h00,← hj']
  have hd : (!![a z,a j,0;a j,0,0;0,0,a j] : Matrix (Fin 3) (Fin 3) ℂ).det =
      -(a j*a j*a j) := by
    rw [Matrix.det_fin_three]
    simp
  rw [hm,hd]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hj.2 hj.2) hj.2)

/-- A unit truncated direction close to full polarization rank two has a
uniformly nonzero leading weight. This uses compactness at fixed length. -/
theorem truncatedHankel_leading_pivot (n : ℕ) (hn : 0 < n) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ (a : Fin n → ℂ) (D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ),
        ‖a‖ = 1 → D.rank ≤ 2 →
        (∀ u v, ‖truncatedDilation a u v-D u v‖ ≤ δ₀) → 1/2 ≤ ‖a ⟨0,hn⟩‖ := by
  let z : Fin n := ⟨0,hn⟩
  let S := Metric.sphere (0 : Fin n → ℂ) 1 ∩ {a | ‖a z‖ ≤ (1/2 : ℝ)}
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_le (continuous_apply z).norm continuous_const)
  let I := Fin 3 → Fin n ⊕ Fin n
  let f (a : Fin n → ℂ) : I × I → ℂ :=
    fun p => ((truncatedDilation a).submatrix p.1 p.2).det
  have hf : Continuous f := continuous_pi fun p =>
    ((continuous_truncatedDilation n).matrix_submatrix p.1 p.2).matrix_det
  by_cases hs : S.Nonempty
  · obtain ⟨a₀, ha₀, hmin⟩ := hS.exists_isMinOn hs hf.norm.continuousOn
    have ha₀' : ‖a₀‖ = 1 ∧ ‖a₀ z‖ ≤ 1/2 := by simpa [S] using ha₀
    have hfpos : 0 < ‖f a₀‖ := by
      by_contra! hz
      have hnorm (i : Fin n) : ‖a₀ i‖ ≤ 1/2 := by
        by_cases hi : i.val = 0
        · have he : i = z := Fin.ext hi
          exact he ▸ ha₀'.2
        by_cases hzero : a₀ i = 0
        · simp [hzero]
        obtain ⟨rows,cols,hne⟩ := truncatedDilation_has_minor a₀ i (by omega) hzero
        have hn' := (norm_le_pi_norm (f a₀) (rows,cols)).trans hz
        exact (hne (norm_eq_zero.mp (le_antisymm hn' (norm_nonneg _)))).elim
      have hb := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)).2 hnorm
      linarith [ha₀'.1]
    let E := min 1 (‖f a₀‖/144)
    refine ⟨E, lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    intro a D ha hr he
    by_contra! hb
    have hmem : a ∈ S := ⟨by simpa using ha,hb.le⟩
    have hbound (k : ℕ) : ‖truncatedWeight a k‖ ≤ 1 := by
      by_cases hk : k < n
      · rw [truncatedWeight,dite_eq_left hk]
        exact (norm_le_pi_norm a _).trans_eq ha
      · simp [truncatedWeight,hk]
    have hA (u v : Fin n ⊕ Fin n) : ‖truncatedDilation a u v‖ ≤ 1 := by
      cases u <;> cases v <;> first | exact hbound _ | norm_num [truncatedDilation]
    have hD (u v : Fin n ⊕ Fin n) : ‖D u v‖ ≤ 2 := by
      have hh := norm_sub_le (truncatedDilation a u v) (truncatedDilation a u v-D u v)
      rw [sub_sub_cancel] at hh
      linarith only [hh,hA u v,he u v,min_le_left 1 (‖f a₀‖/144)]
    have hnorm : ‖f a‖ ≤ 72*E := by
      apply (pi_norm_le_iff_of_nonneg (by dsimp [E]; positivity)).2
      rintro ⟨rows,cols⟩
      have hz := (rank_le_iff_minors_zero D 2).mp hr rows cols
      have hh := det_three_bound (B := 2) (by norm_num)
        (show 0 ≤ E by dsimp [E]; positivity) ((truncatedDilation a).submatrix rows cols)
        (D.submatrix rows cols) (fun i j => (hA _ _).trans (by norm_num)) (fun i j => hD _ _)
        (fun i j => he _ _)
      rw [hz,sub_zero] at hh
      change ‖((truncatedDilation a).submatrix rows cols).det‖ ≤ _
      norm_num at hh
      exact hh
    have hh : ‖f a₀‖ ≤ ‖f a‖ := hmin hmem
    have hE : E ≤ ‖f a₀‖/144 := min_le_right _ _
    linarith only [hh,hnorm,hE,hfpos]
  · refine ⟨1,by norm_num,le_rfl,?_⟩
    intro a D ha hr he
    by_contra! hb
    exact hs ⟨a,⟨by simpa using ha,hb.le⟩⟩

/-- The normalized last-weight estimate for all sufficiently accurate
rank-two perturbations of a truncated dilation. -/
theorem truncatedHankel_last_weight (n : ℕ) (hn : 2 ≤ n) :
    ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ (a : Fin n → ℂ) (D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
        (δ : ℝ), 0 ≤ δ → δ ≤ δ₀ → ‖a‖ = 1 → D.rank ≤ 2 →
        (∀ u v, ‖truncatedDilation a u v-D u v‖ ≤ δ) →
        ‖a ⟨n-1,by omega⟩‖ ≤ C*δ^((n-1 : ℝ)/n) := by
  obtain ⟨C,hC,hestimate⟩ := truncatedHankel_last_weight_of_pivot n hn
  obtain ⟨δ₀,hδ₀,hδ₁,hpivot⟩ := truncatedHankel_leading_pivot n (by omega)
  refine ⟨C,δ₀,hC,hδ₀,hδ₁,?_⟩
  intro a D δ hδ hδ' ha hr he
  exact hestimate a D δ hδ (hδ'.trans hδ₁) ha.le
    (hpivot a D ha hr (fun u v => (he u v).trans hδ')) hr he

end Incidence.BilinearTensor
