module

public import CRT.Algebraic.Observation.FrameMoment
public import CRT.Algebraic.Observation.Coupling
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# From a kernel graph to fractional transport

Squared coordinates of the two orthonormal lists give a partial plan.
For q between one and two the frame estimate and a power mean inequality
have the required opposite directions. The result applies to every
completion, without requiring a permutation in its kernel.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure
open Matrix Finset
variable {n l k h : ℕ} {s : Fin n → ℝ} {q : ℝ} {A D : Sq n}

private theorem fullMass {x : Fin l → Port n} (hx : Orthonormal ℂ x) (a : Fin l) :
    ∑ i, ‖x a i‖^2 = 1 := by
  rw [← EuclideanSpace.norm_sq_eq,hx.1,one_pow]

/-- Couple squared coordinates of corresponding columns. Extra nullity
is allowed and only increases the necessary cost. -/
theorem frameCoupling (p : ∀ i, 0 ≤ s i) (m : Antitone s)
    (hn : h ≤ n) (hl : n ≤ h+l) {x y : Fin l → Port n}
    (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y) :
    pairSum h s ≤ ∑ a, (∑ i, ‖x a i‖^2 * s i) * (∑ j, ‖y a j‖^2 * s j) := by
  let W i j := ∑ a, ‖x a i‖^2 * ‖y a j‖^2
  have row (i) : ∑ j, W i j = ∑ a, ‖x a i‖^2 := by
    unfold W
    rw [sum_comm]
    simp only [← mul_sum,fullMass hy,mul_one]
  have col (j) : ∑ i, W i j ≤ 1 := by
    unfold W
    rw [sum_comm]
    simp only [← sum_mul,fullMass hx,one_mul]
    exact rowMass hy j
  have mass : (n:ℝ)-h ≤ ∑ i, ∑ j, W i j := by
    simp_rw [row]
    rw [sum_comm]
    simp only [fullMass hx,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact sub_le_iff_le_add'.mpr (by exact_mod_cast hl)
  refine (partialLower hn p m W (fun _ _ => by unfold W; positivity)
    (fun i => (row i).le.trans (rowMass hx i)) col mass).trans_eq ?_
  simp only [W,sum_mul,mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ i j a, ‖x a i‖^2 * ‖y a j‖^2 * (s i * s j) =
    ‖x a i‖^2 * s i * (‖y a j‖^2 * s j) by intros; ring]
  conv_lhs =>
    arg 2
    ext j
    rw [sum_comm]
  rw [sum_comm]

private theorem columnMean (p : ∀ i, 0 < s i) (hq : 0 < q) (hu : q ≤ 2)
    (x : Port n) (hx : ‖x‖ = 1) :
    ∑ i, ‖x i‖^2 * s i ^ q ≤ ‖portMap (spectrum s) x‖ ^ q := by
  have e : ‖portMap (spectrum s) x‖^2 = ∑ i, ‖x i‖^2 * s i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply sum_congr rfl
    intro i _
    change ‖(spectrum s *ᵥ x.ofLp) i‖^2 = _
    rw [spectrum,mulVec_diagonal,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,mul_comm]
  have power (a : ℝ) (ha : 0 ≤ a) : (a^q)^(2/q) = a^2 := by
    rw [← Real.rpow_mul ha,mul_div_cancel₀ _ hq.ne',Real.rpow_two]
  apply (Real.rpow_le_rpow_iff (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (p i).le q)) (by positivity) (by positivity : 0 < 2/q)).mp
  rw [power _ (norm_nonneg _),e]
  have j := Real.rpow_arith_mean_le_arith_mean_rpow univ
    (fun i => ‖x i‖^2) (fun i => s i ^ q) (fun _ _ => sq_nonneg _)
    (by rw [← EuclideanSpace.norm_sq_eq,hx,one_pow])
    (fun i _ => Real.rpow_nonneg (p i).le _) (show 1 ≤ 2/q by rwa [le_div_iff₀ hq,one_mul])
  simpa only [fun i => power (s i) (p i).le] using j

/-- The product of the p-th moments dominates the squared
opposite-tail sum in the form S² ≤ M(A) M(D), for p = 2q in [2,4]. -/
theorem momentLower (p : ∀ i, 0 < s i) (m : Antitone s) (lo : 1 ≤ q) (hi : q ≤ 2)
    (hn : h ≤ n) (eq : n+h = 2*k) (fit : Fits A (spectrum s) D k) :
    pairSum h (fun i => s i ^ q) ^ 2 ≤ moment q A * moment q D := by
  obtain ⟨l,x,y,dim,hx,hy,r⟩ := graphFrames p fit
  have hq : 0 < q := by linarith
  have cl := frameCoupling (fun i => Real.rpow_nonneg (p i).le q)
    (fun _ _ a => Real.rpow_le_rpow (p _).le (m a) hq.le) hn (by omega : n ≤ h+l) hx hy
  have bound : pairSum h (fun i => s i ^ q) ≤
      ∑ i, ‖portMap A (x i)‖^q * ‖portMap D (y i)‖^q := by
    apply cl.trans
    apply sum_le_sum
    intro i _
    apply (mul_le_mul (columnMean p hq hi _ (hx.1 i)) (columnMean p hq hi _ (hy.1 i))
      (by apply sum_nonneg; intro j _; exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (p j).le _))
      (by positivity)).trans_eq
    obtain ⟨t,ht,a,b⟩ := r i
    have e := congrArg norm b
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,norm_neg] at e
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),a,norm_neg,norm_smul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,← e]
    ring_nf
  have nn : 0 ≤ pairSum h (fun i => s i ^ q) := by
    apply sum_nonneg
    intro i _
    split
    · exact mul_nonneg (Real.rpow_nonneg (p _).le _) (Real.rpow_nonneg (p _).le _)
    · exact le_rfl
  apply (pow_le_pow_left₀ nn bound 2).trans
  apply (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖portMap A (x i)‖^q)
    (fun i => ‖portMap D (y i)‖^q)).trans
  have pow (a : ℝ) (ha : 0 ≤ a) : (a^q)^2 = (a^2)^q := by
    rw [← Real.rpow_mul_natCast ha,← Real.rpow_natCast_mul ha,mul_comm]
  simp_rw [fun a : Port n => pow ‖a‖ (norm_nonneg _)]
  exact mul_le_mul ((momentFrame A lo).2 ⟨l,x,hx,rfl⟩)
    ((momentFrame D lo).2 ⟨l,y,hy,rfl⟩) (by positivity) (by unfold moment; positivity)

end Incidence.Pure
