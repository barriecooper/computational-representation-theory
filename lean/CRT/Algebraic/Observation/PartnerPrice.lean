module

public import CRT.Algebraic.Observation.KernelPartner

/-!
# Charging the second test against the same multiplier
-/

@[expose] public section
noncomputable section
namespace Incidence.Guard.Partner
open LinearMap Module
open scoped InnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [FiniteDimensional ℝ V] {F S L P : V →ₗ[ℝ] V} {G H U B : ℝ}

private theorem square {X Z k : ℝ} (g : 0 < G) (h : 0 < H)
    (a : H*X^2 + G*Z^2 ≤ G*H) :
    (4*G+H)*X^2+G*Z^2+k*Z ≤ (4*G+H)*G+H*k^2/(16*G^2) := by
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ h).mp
  linear_combination 16*G^2*(4*G+H)*a + sq_nonneg (8*G^2*Z-H*k)

variable (t : Partner F S L P)
include t

/-- A necessary scalar inequality, allowing upward rounding of both budgets. -/
theorem price (z : ∃ u, F u = 0 ∧ u ≠ 0) (a : Bound F P G H)
    (g : 0 < G) (h : 0 < H) (small : H < 1) (u : 0 ≤ U) (cap : G ≤ U^2)
    (b : 0 ≤ B) (tilt : H ≤ (1-H)*B^2) :
    1/4+G ≤ (4*G+H)*G+(1+4*G)*B*U+H*(4*G*U+1/2+(1/2+2*G)*B)^2/(16*G^2) := by
  obtain ⟨p,q,hp,unit,ker,qq,qb⟩ := t.tilted z a small
  have bound : ‖q‖ ≤ B := by
    have := (mul_le_mul_iff_right₀ (sub_pos.mpr small)).mp (qb.trans tilt)
    nlinarith
  obtain ⟨x,e,lift,budget⟩ := dualLift t.sym g h (S p) (by
    intro y
    apply le_trans _ (a y)
    have eq : P (S p) = S p := by rw [t.flip,hp,sub_zero]
    rw [← eq,t.adj,← sq_abs]
    have i := abs_real_inner_le_norm (S p) (P y)
    rw [t.sign,unit,one_mul] at i
    exact pow_le_pow_left₀ (abs_nonneg _) i 2)
  have xu : ‖x‖ ≤ U := by
    have r : ‖x‖^2 ≤ G := by
      apply (mul_le_mul_iff_right₀ h).mp
      nlinarith [mul_nonneg g.le (sq_nonneg ‖e‖)]
    nlinarith
  have d1 := (le_abs_self _).trans (abs_real_inner_le_norm (S p) e)
  rw [t.sign,unit,one_mul] at d1
  have d2 := (le_abs_self _).trans (abs_real_inner_le_norm (S q) e)
  rw [t.sign] at d2
  have d3 := (le_abs_self _).trans (abs_real_inner_le_norm (L q) x)
  rw [t.iso] at d3
  have d4 := (neg_le_abs _).trans (abs_real_inner_le_norm (S e) (L x))
  rw [t.sign,t.iso] at d4
  have r2 := d2.trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  have r3 := d3.trans (mul_le_mul bound xu (norm_nonneg _) b)
  have r4 := d4.trans (mul_le_mul_of_nonneg_left xu (norm_nonneg _))
  have c := a (S x)
  rw [t.partnerSq unit lift,t.sign] at c
  have eq := t.partnerEq unit hp qq ker lift
  have low := t.lower hp unit x
  have sq := square (k := 4*G*U+1/2+(1/2+2*G)*B) g h budget
  linear_combination low + c - (1/2+2*G)*eq + d1/2 + (1/2+2*G)*r2 +
    (1+4*G)*r3 + 4*G*r4 + sq

end Incidence.Guard.Partner
