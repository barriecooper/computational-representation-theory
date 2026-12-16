module

public import CRT.Boolean.Quadratic.Walsh

/-!
# Walsh bias detects small polar rank

Squaring the signed sum and summing over translations kills every
direction outside the radical. This argument includes affine offsets
and uses no nondegeneracy assumption.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic

open Module Submodule
variable {V : Type} [AddCommGroup V] [Fintype V]

private theorem square_sum (q : V → F) :
    walsh q ^ 2 = ∑ a : V, walsh (diff q a) := by
  rw [sq, walsh, Finset.sum_mul]
  unfold walsh
  rw [Finset.sum_comm (f := fun a x => sign (diff q a x))]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  symm
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun a =>
    (show ∀ u v : F, sign (v+u) = sign u * sign v by decide) (q x) (q (x+a))

variable [Module F V] {q : V → F}

private theorem outside_radical (h : Quad q) (a : V) (ha : a ∉ (form h).ker) :
    walsh (diff q a) = 0 := by
  obtain ⟨b,hb⟩ : ∃ b, pol q a b = 1 := by
    by_contra! hn
    apply ha
    apply LinearMap.mem_ker.mpr
    ext b
    exact (show ∀ c : F, c ≠ 1 → c = 0 by decide) _ (hn b)
  have neg : walsh (diff q a) = -walsh (diff q a) := by
    unfold walsh
    rw [← Finset.sum_neg_distrib]
    apply Fintype.sum_equiv (Equiv.addRight b)
    intro x
    have e := congrFun (congrFun (h a) x) b
    have c : diff q a b + diff q a 0 = 1 := by
      rw [symm_pol] at hb
      change q (b+a) + q b + (q (0+a) + q 0) = 1
      rw [zero_add, ← add_assoc]
      exact hb
    change diff q a (x+b) + diff q a x + diff q a b + diff q a 0 = 0 at e
    exact (show ∀ u v w z : F, u+v+w+z = 0 → w+z = 1 → sign v = -sign u by decide)
      _ _ _ _ e c
  omega

private theorem binary_card (V : Type) [AddCommGroup V] [Fintype V] [Module F V] :
    (Fintype.card V : ℤ) = 2 ^ finrank F V := by
  classical
  rw [Fintype.card_congr (Module.finBasis F V).equivFun.toEquiv,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
  rfl

theorem bias_square (h : Quad q) :
    walsh q ^ 2 ≤ (2 : ℤ) ^ (finrank F (form h).ker + finrank F V) := by
  classical
  rw [square_sum]
  calc
    _ ≤ ∑ a : V, if a ∈ (form h).ker then (Fintype.card V : ℤ) else 0 := by
      refine Finset.sum_le_sum fun a _ => ?_
      split
      · have e := Finset.sum_le_card_nsmul Finset.univ
          (fun x => sign (diff q a x)) 1
          (fun x _ => (show ∀ c : F, sign c ≤ 1 by decide) _)
        simpa [walsh] using e
      next ha => exact (outside_radical h a ha).le
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        ← Fintype.card_subtype (fun a => a ∈ (form h).ker), pow_add, ← binary_card V]
      exact congrArg (· * (Fintype.card V : ℤ)) (binary_card (form h).ker)

/-- Any quadratic with absolute bias at least 2^(-k) has rank at most 2k. -/
theorem bias_rank (h : Quad q) (k : ℕ)
    (e : (Fintype.card V : ℤ) ≤ 2^k * |walsh q|) : polarRank h ≤ 2*k := by
  rw [binary_card] at e
  have sqr := pow_le_pow_left₀ (by exact pow_nonneg (by decide : (0:ℤ) ≤ 2) _) e 2
  rw [mul_pow, sq_abs, ← pow_mul, ← pow_mul] at sqr
  have b := sqr.trans (mul_le_mul_of_nonneg_left (bias_square h)
    (pow_nonneg (by decide : (0:ℤ) ≤ 2) _))
  rw [← pow_add] at b
  have c := (pow_le_pow_iff_right₀ (by decide : (1:ℤ) < 2)).mp b
  have d := (form h).finrank_range_add_finrank_ker
  unfold polarRank
  omega

/-- Strict bias gives a strict rank improvement at a power-of-two threshold. -/
theorem bias_rank_lt (h : Quad q) (k : ℕ)
    (e : (Fintype.card V : ℤ) < 2^k * |walsh q|) : polarRank h < 2*k := by
  rw [binary_card] at e
  have sqr := pow_lt_pow_left₀ e (pow_nonneg (by decide : (0:ℤ) ≤ 2) _) (by decide : 2 ≠ 0)
  rw [mul_pow, sq_abs, ← pow_mul, ← pow_mul] at sqr
  have b := sqr.trans_le (mul_le_mul_of_nonneg_left (bias_square h)
    (pow_nonneg (by decide : (0:ℤ) ≤ 2) _))
  rw [← pow_add] at b
  have c := (pow_lt_pow_iff_right₀ (by decide : (1:ℤ) < 2)).mp b
  have d := (form h).finrank_range_add_finrank_ker
  unfold polarRank
  omega

end Incidence.BooleanQuadratic
