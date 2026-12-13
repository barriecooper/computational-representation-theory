module

public import CRT.Algebraic.Deformation.Lifting.ParallelMultiplication

/-!
Two repeated-index tests recover each row from a polarized cubic. All estimates use the
coefficient sup norm. The sum of the two scaled row norms avoids dividing by a possibly small
operand.
-/

@[expose] public section

namespace Incidence.BilinearTensor

open ProductWitnessTangent ProjectiveProductPrograms
open scoped Matrix
noncomputable section

abbrev Blocks (n : ℕ) := Fin n ⊕ Fin n

variable {n : ℕ}

theorem attained_coordinate {ι : Type} [Fintype ι] [Nonempty ι] (L : ι → ℂ) :
    ∃ i, ‖L i‖ = ‖L‖ := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖L j‖) Finset.univ_nonempty
  exact ⟨i,le_antisymm (norm_le_pi_norm _ _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun j => hi j (Finset.mem_univ _))⟩

private theorem isolate {x y : ℂ} {E : ℝ} (h : ‖x + y‖ ≤ E) : ‖x‖ ≤ E + ‖y‖ := by
  simpa using (norm_sub_le (x+y) y).trans (add_le_add_left h _)

private theorem opposite {ι : Type} [Fintype ι] (x : Fin n → ι)
    (L R : ι → ℂ) (i : Fin n) (hi : ‖L (x i)‖ = ‖L‖) (hl : 0 < ‖L‖)
    {δ : ℝ} (h : ∀ j k, ‖L (x j)*R (x k)+R (x j)*L (x k)‖ ≤ δ*‖L‖*‖R‖) (j : Fin n) :
    ‖R (x j)‖ ≤ 2*δ*‖R‖ := by
  have h1 := h i i
  rw [mul_comm (R _),← two_mul,norm_mul,Complex.norm_ofNat,norm_mul,hi] at h1
  have h2 := isolate (h i j)
  rw [norm_mul,norm_mul,hi] at h2
  apply le_of_mul_le_mul_left _ hl
  nlinarith only [h1,h2,mul_le_mul_of_nonneg_left (norm_le_pi_norm L (x j))
    (norm_nonneg (R (x i))),mul_nonneg hl.le (norm_nonneg (R (x i)))]

def cubicTerm (L : Blocks n → ℂ) (v : Fin n → ℂ) (i j k : Blocks n) :=
  L i*truncatedDilation v j k + L j*truncatedDilation v i k + L k*truncatedDilation v i j

private theorem hankel_norm (v : Fin n → ℂ) (i j : Fin n) : ‖truncatedHankel v i j‖ ≤ ‖v‖ := by
  unfold truncatedHankel truncatedWeight
  split
  · exact norm_le_pi_norm _ _
  · simp

private theorem recover (hn : 0 < n) (L R : Blocks n → ℂ) (u v : Fin n → ℂ)
    (x y : Fin n → Blocks n) (hxx : ∀ w i j, truncatedDilation w (x i) (x j) = 0)
    (hxy : ∀ w i j, truncatedDilation w (x i) (y j) = truncatedHankel w i j)
    (i : Fin n) (hi : ‖L (x i)‖ = ‖L‖) {δ E : ℝ} (hd : 0 ≤ δ)
    (hr : ∀ k, ‖R (x k)‖ ≤ 2*δ*‖R‖)
    (h : ∀ i j k, ‖cubicTerm L v i j k + cubicTerm R u i j k‖ ≤ E) :
    ‖L‖*‖v‖ ≤ 2*E + 8*δ*(‖R‖*‖u‖) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨j,hj⟩ := attained_coordinate v
  have hb (k : Fin n) :
      ‖L (x i)*truncatedHankel v k j + L (x k)*truncatedHankel v i j‖ ≤
        E + 4*δ*(‖R‖*‖u‖) := by
    have hh := h (x i) (x k) (y j)
    simp only [cubicTerm,hxx,hxy,mul_zero,add_zero] at hh
    refine (isolate hh).trans (add_le_add le_rfl ((norm_add_le _ _).trans ?_))
    rw [norm_mul,norm_mul]
    have hx (a b : Fin n) := mul_le_mul (hr a) (hankel_norm u b j)
      (norm_nonneg _) (by positivity)
    linarith only [hx i k,hx k i]
  have hh := hb i
  rw [← two_mul,norm_mul,Complex.norm_ofNat,norm_mul,hi] at hh
  let o : Fin n := ⟨0,hn⟩
  have hz : truncatedHankel v o j = v j := by simp [truncatedHankel,truncatedWeight,o]
  have hh' := isolate (hb o)
  rw [hz,norm_mul,norm_mul,hi,hj] at hh'
  nlinarith only [hh,hh',mul_le_mul_of_nonneg_right (norm_le_pi_norm L (x o))
    (norm_nonneg (truncatedHankel v i j)),mul_nonneg (norm_nonneg L) (norm_nonneg (truncatedHankel v i j))]

theorem cubic_recovery (hn : 0 < n) (L R : Blocks n → ℂ) (u v : Fin n → ℂ)
    (hl : 0 < ‖L‖) (hr : 0 < ‖R‖) {δ E : ℝ} (hd : 0 ≤ δ) (hs : δ ≤ 1/16)
    (hp : ∀ i j, ‖L (.inl i)*R (.inl j)+R (.inl i)*L (.inl j)‖ ≤ δ*‖L‖*‖R‖)
    (hq : ∀ i j, ‖L (.inr i)*R (.inr j)+R (.inr i)*L (.inr j)‖ ≤ δ*‖L‖*‖R‖)
    (h : ∀ i j k, ‖cubicTerm L v i j k + cubicTerm R u i j k‖ ≤ E) :
    ‖L‖*‖v‖ + ‖R‖*‖u‖ ≤ 8*E := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have aux (x y : Fin n → Blocks n) (hc : ∀ a, (∃ i, a = x i) ∨ (∃ i, a = y i))
      (xx : ∀ w i j, truncatedDilation w (x i) (x j) = 0)
      (yy : ∀ w i j, truncatedDilation w (y i) (y j) = 0)
      (xy : ∀ w i j, truncatedDilation w (x i) (y j) = truncatedHankel w i j)
      (yx : ∀ w i j, truncatedDilation w (y i) (x j) = truncatedHankel w i j)
      (hx : ∀ i j, ‖L (x i)*R (x j)+R (x i)*L (x j)‖ ≤ δ*‖L‖*‖R‖)
      (hy : ∀ i j, ‖L (y i)*R (y j)+R (y i)*L (y j)‖ ≤ δ*‖L‖*‖R‖)
      (i : Fin n) (hi : ‖L (x i)‖ = ‖L‖) : ‖L‖*‖v‖ + ‖R‖*‖u‖ ≤ 8*E := by
    have h1 := opposite x L R i hi hl hx
    have ha := recover hn L R u v x y xx xy i hi hd h1 h
    obtain ⟨a,ha'⟩ := attained_coordinate R
    rcases hc a with ⟨j,rfl⟩|⟨j,rfl⟩
    · nlinarith [h1 j]
    have h2 := opposite y R L j ha' hr (δ := δ) (fun s t => by
      rw [add_comm,mul_right_comm δ]
      exact hy s t)
    have hb := recover hn R L v u y x yy yx j ha' hd h2
      (fun s t w => by rw [add_comm]; exact h s t w)
    linarith only [ha,hb,mul_le_mul_of_nonneg_right hs (show 0 ≤ ‖L‖*‖v‖ + ‖R‖*‖u‖ by positivity)]
  have ht (w : Fin n → ℂ) (i j : Fin n) :
      truncatedDilation w (.inr i) (.inl j) = truncatedHankel w i j := by
    change truncatedWeight w (j.val+i.val) = truncatedWeight w (i.val+j.val)
    rw [add_comm]
  obtain ⟨i|i,hi⟩ := attained_coordinate L
  · exact aux .inl .inr (by rintro (a|a) <;> simp) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) ht hp hq i hi
  · exact aux .inr .inl (by rintro (a|a) <;> simp) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      ht (fun _ _ _ => rfl) hq hp i hi

def polarTerm (L : Blocks n → ℂ) (D : Matrix (Blocks n) (Blocks n) ℂ) (i j k : Blocks n) :=
  L i*D j k + L j*D i k + L k*D i j

theorem polarTerm_error (L : Blocks n → ℂ) (v : Fin n → ℂ)
    (D : Matrix (Blocks n) (Blocks n) ℂ) {δ : ℝ} (_hd : 0 ≤ δ)
    (h : ∀ i j, ‖truncatedDilation v i j - D i j‖ ≤ δ*‖v‖) (i j k : Blocks n) :
    ‖cubicTerm L v i j k - polarTerm L D i j k‖ ≤ 3*δ*(‖L‖*‖v‖) := by
  have aux (a b c) : ‖L a*truncatedDilation v b c - L a*D b c‖ ≤ ‖L‖*(δ*‖v‖) := by
    rw [← mul_sub,norm_mul]
    exact mul_le_mul (norm_le_pi_norm _ _) (h b c) (norm_nonneg _) (norm_nonneg _)
  unfold cubicTerm polarTerm
  rw [add_sub_add_comm,add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (aux i j k) (aux j i k))) (aux k i j)).trans (by linarith))

theorem residual_bound (hn : 0 < n) (L R : Blocks n → ℂ) (a u v : Fin n → ℂ)
    (D : (Fin n → ℂ) → Matrix (Blocks n) (Blocks n) ℂ)
    (hl : 0 < ‖L‖) (hr : 0 < ‖R‖) {δ : ℝ} (hd : 0 ≤ δ) (hs : δ ≤ 1/128)
    (he : ∀ w i j, ‖truncatedDilation w i j - D w i j‖ ≤ δ*‖w‖)
    (hq : ∀ i j, D a i j = L i*R j + R i*L j)
    (hc : ∀ i j k, ‖polarTerm L (D v) i j k + polarTerm R (D u) i j k‖ ≤ δ*‖a‖) :
    ‖a‖ ≤ 4*‖L‖*‖R‖ ∧ ‖u‖ ≤ 64*δ*‖L‖ ∧ ‖v‖ ≤ 64*δ*‖R‖ := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have ha : ‖a‖ ≤ 4*‖L‖*‖R‖ := by
    obtain ⟨j,hj⟩ := attained_coordinate a
    let o : Fin n := ⟨0,hn⟩
    have hh := he a (.inl o) (.inr j)
    have hx : truncatedDilation a (.inl o) (.inr j) = a j := by
      change truncatedWeight a (0+j.val) = _
      simp [truncatedWeight]
    rw [hx,hq] at hh
    have hu := norm_add_le (L (.inl o)*R (.inr j)) (R (.inl o)*L (.inr j))
    rw [norm_mul,norm_mul] at hu
    have h1 := mul_le_mul (norm_le_pi_norm L (.inl o)) (norm_le_pi_norm R (.inr j))
      (norm_nonneg _) hl.le
    have h2 := mul_le_mul (norm_le_pi_norm R (.inl o)) (norm_le_pi_norm L (.inr j))
      (norm_nonneg _) hr.le
    have h3 := norm_sub_norm_le (a j) (L (.inl o)*R (.inr j)+R (.inl o)*L (.inr j))
    rw [hj] at h3
    linarith only [h1,h2,h3,hu,hh,mul_le_mul_of_nonneg_right hs (norm_nonneg a),norm_nonneg a]
  have hp (i j) (hz : truncatedDilation a i j = 0) :
      ‖L i*R j + R i*L j‖ ≤ 4*δ*‖L‖*‖R‖ := by
    have hh := he a i j
    rw [hz,zero_sub,norm_neg,hq] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left ha hd]
  have hb := cubic_recovery hn L R u v hl hr (δ := 4*δ) (by positivity) (by linarith)
    (fun i j => hp _ _ rfl) (fun i j => hp _ _ rfl)
    (E := 3*δ*(‖L‖*‖v‖)+3*δ*(‖R‖*‖u‖)+δ*‖a‖) (by
      intro i j k
      have hh := add_le_add (polarTerm_error L v _ hd (he v) i j k)
        (polarTerm_error R u _ hd (he u) i j k)
      refine le_trans ?_ (add_le_add ((norm_add_le _ _).trans hh) (hc i j k))
      exact (norm_add_le _ _).trans' (le_of_eq (by congr 1; abel)))
  have hh : ‖L‖*‖v‖ + ‖R‖*‖u‖ ≤ 64*δ*‖L‖*‖R‖ := by
    linarith only [hb,mul_le_mul_of_nonneg_left ha hd,
      mul_le_mul_of_nonneg_right hs (show 0 ≤ ‖L‖*‖v‖ + ‖R‖*‖u‖ by positivity),
      show 0 ≤ δ*‖L‖*‖R‖ by positivity]
  exact ⟨ha,le_of_mul_le_mul_left (by linarith only [hh,show 0 ≤ ‖L‖*‖v‖ by positivity]) hr,
    le_of_mul_le_mul_left (by linarith only [hh,show 0 ≤ ‖R‖*‖u‖ by positivity]) hl⟩
end
end Incidence.BilinearTensor
