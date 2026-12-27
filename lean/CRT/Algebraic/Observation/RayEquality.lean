module

public import CRT.Algebraic.Observation.RayDual
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Forced allocation at the sharp batch price
Saturation confines every scale to the two contact points. Perturbing
the witness makes the linear term of the slack vanish as well.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three.Design
variable {I : Type} [Fintype I] (s : I → ℝ)
  (a : ∀ i, s i ∈ Set.Icc (0 : ℝ) 2) (k : ℕ) (h : Clears (rays s) (288*k))
  (n : Fintype.card I = 111*k)
include a h n

/-- No other scale occurs in a minimum-price schedule. -/
theorem contacts (i : I) : s i = 1 ∨ s i = 2 := by
  have b := (batches_clear _ _).mp h (tilt 0)
  rw [(tilted 0 0).1] at b
  have z (j : I) (_ : j ∈ Finset.univ) : 0 ≤ 192 - power (s j) (tilt 0) :=
    sub_nonneg.mpr (capped _ (a j))
  have eq : ∑ j, (192 - power (s j) (tilt 0)) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg z)
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul]
    push_cast
    linarith
  exact active _ (a i) (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg z).mp eq i
    (Finset.mem_univ _))).symm

/-- Equality forces both multiplicities, up to relabelling. -/
theorem allocation :
    (Finset.univ.filter (fun i => s i = 1)).card = 98*k ∧
    (Finset.univ.filter (fun i => s i = 2)).card = 13*k := by
  let m := (Finset.univ.filter (fun i => s i = 1)).card
  let l := (Finset.univ.filter (fun i => s i = 2)).card
  have split (f : ℝ → ℝ) : ∑ i, f (s i) = m * f 1 + l * f 2 := by
    dsimp only [m,l]
    rw [← nsmul_eq_mul,← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_const,
      Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases contacts s a k h n i with e|e <;> norm_num [e]
  have count := split (fun _ => 1)
  simp [n] at count
  have poly (x : ℝ) : 0 ≤ (12*m+48*l-576*k)*(x*x) +
      (-96*m+192*l+6912*k)*x + 0 := by
    have p := (batches_clear _ _).mp h (tilt x)
    rw [split (fun t => power t (tilt x)),(tilted x 1).1,
      (tilted x 1).2,(tilted x 2).2] at p
    linarith
  have z := discrim_le_zero poly
  rw [discrim,mul_zero,sub_zero] at z
  have linear := sq_eq_zero_iff.mp (le_antisymm z (sq_nonneg _))
  change m = 98*k ∧ l = 13*k
  constructor
  · have : (m : ℝ) = 98*k := by linarith
    exact_mod_cast this
  have : (l : ℝ) = 13*k := by linarith
  exact_mod_cast this

end Incidence.Three.Design
