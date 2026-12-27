module

public import CRT.Algebraic.Deformation.Lifting.RadiusSlope

/-!
# Choosing a radius
Two sign tests and a clipping operation suffice. The crossing need
not minimise the active branch.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
variable {n : ℕ} {H δ a b c x y : ℝ}

/-- Signed comparison with the last coordinate after clearing denominators. -/
def balance (n : ℕ) (H δ x : ℝ) := H*x^(n+(n-1)) - δ*(1-x)

/-- There is only one crossing on the positive axis. -/
theorem balance_lt (n : ℕ) (hp : 0 ≤ H) (hd : 0 < δ) (hx : 0 ≤ x) (l : x < y) :
    balance n H δ x < balance n H δ y :=
  by
    unfold balance
    have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx l.le (n+(n-1))) hp
    linarith [mul_lt_mul_of_pos_left (show 1-y < 1-x by linarith) hd]

/-- The crossing lies strictly inside the unit interval. -/
theorem crossing (hn : 2 ≤ n) (hp : 0 < H) (hd : 0 < δ) :
    ∃ b ∈ Set.Ioo (0:ℝ) 1, balance n H δ b = 0 := by
  have l : balance n H δ 0 < 0 := by simp [balance,zero_pow (show n+(n-1) ≠ 0 by omega),hd]
  have u : 0 < balance n H δ 1 := by simp [balance,hp]
  obtain ⟨b,m,e⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    (f := balance n H δ) (by unfold balance;fun_prop) (show (0:ℝ) ∈ _ from ⟨l.le,u.le⟩)
  exact ⟨b,⟨m.1.lt_of_ne (by rintro rfl;linarith),m.2.lt_of_ne (by rintro rfl;linarith)⟩,e⟩

private theorem compareAt (hn : 2 ≤ n) (H δ : ℝ) (hx : 0 < x) :
    (wrap n H δ x - δ/x^(n-1))*x^(n-1) = balance n H δ x := by
  rw [sub_mul,div_mul_cancel₀ _ (by positivity),wrap,add_mul,div_mul_eq_mul_div,
    balance,pow_add,show n-1 = n-2+1 by omega,pow_succ]
  field_simp
  ring

/-- Last-coordinate error decreases strictly. -/
theorem last_lt (hn : 2 ≤ n) (hd : 0 < δ) (hx : 0 < x) (l : x < y) :
    δ/y^(n-1) < δ/x^(n-1) :=
  div_lt_div_of_pos_left hd (by positivity) (pow_lt_pow_left₀ l hx.le (by omega))

/-- Clip the larger of the two thresholds to the permitted interval. -/
def choice (a b c : ℝ) := max c (min 1 (max a b))

/-- Every other feasible radius strictly loses. -/
theorem strictChoice (hn : 2 ≤ n) (hp : 0 < H) (hd : 0 < δ)
    (ha : 0 ≤ a) (ea : turn n H δ a = 0) (hb : 0 < b) (eb : balance n H δ b = 0)
    (hc : 0 < c) (cx : c ≤ x) (xu : x ≤ 1) (ne : x ≠ choice a b c) :
    envelope n H δ (choice a b c) < envelope n H δ x := by
  let y := choice a b c
  have cy : c ≤ y := le_max_left _ _
  have hy := hc.trans_le cy
  have hx := hc.trans_le cx
  have sign := compareAt hn H δ hy
  have pos : 0 < y^(n-1) := by positivity
  change max (wrap n H δ y) (δ/y^(n-1)) < max (wrap n H δ x) (δ/x^(n-1))
  rcases lt_or_gt_of_ne ne with l|l
  · have yq : y ≤ max a b := by
      have t := (lt_max_iff.mp l).resolve_left cx.not_gt
      exact max_le (cx.trans (t.le.trans (min_le_right _ _))) (min_le_right _ _)
    have d := (last_lt hn hd hx l).trans_le (le_max_right (wrap n H δ x) _)
    refine max_lt ?_ d
    by_cases s : b < y
    · exact (before hn hp ea hx l ((le_max_iff.mp yq).resolve_right s.not_ge)).trans_le
        (le_max_left _ _)
    have h : balance n H δ y ≤ 0 := by
      rcases (le_of_not_gt s).eq_or_lt with e|e
      · rw [e,eb]
      exact (balance_lt n hp.le hd hy.le e).le.trans_eq eb
    exact lt_of_le_of_lt (sub_nonpos.mp (nonpos_of_mul_nonpos_left (sign.le.trans h) pos)) d
  · have q : max a b ≤ y := by
      have t : min 1 (max a b) ≤ y := le_max_right _ _
      exact (min_le_iff.mp t).resolve_left (show y < 1 from l.trans_le xu).not_ge
    have h : 0 ≤ balance n H δ y := by
      rcases ((le_max_right _ _).trans q).eq_or_lt with e|e
      · rw [← e,eb]
      exact eb.ge.trans (balance_lt n hp.le hd hb.le e).le
    rw [max_eq_left (sub_nonneg.mp (nonneg_of_mul_nonneg_left (h.trans_eq sign.symm) pos))]
    exact (after hn hp ha ea hy l ((le_max_left _ _).trans q)).trans_le (le_max_left _ _)

end Incidence.BilinearTensor.Noisy
