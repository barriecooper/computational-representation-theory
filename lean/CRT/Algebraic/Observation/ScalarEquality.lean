module

public import CRT.Algebraic.Observation.ScalarPrice

/-!
# Equality forces the two radial totals without symmetry
Take the trace over both perturbed test directions. At a tight budget
its derivative vanishes. Angles and individual labels need not be fixed.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three.Design
variable {I : Type} [Fintype I] (v : I → Plane) (a : ∀ i, Admissible (v i))
  (k : ℕ) (h : Clears v (288*k)) (n : Fintype.card I = 666*k)

include a h n in
/-- All optimal real probes lie on the two contact circles. -/
theorem circles (i : I) : mass (v i) = 2 ∨ mass (v i) = 8 := by
  have z (j : I) (_ : j ∈ Finset.univ) : 0 ≤ 16/37 - meanResponse (v j) :=
    sub_nonneg.mpr (scalar_cap _ (a j))
  have eq : ∑ j, (16/37 - meanResponse (v j)) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg z)
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul]
    push_cast
    linarith [test_bound v h]
  exact contact_radius _ (a i) (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg z).mp eq i
    (Finset.mem_univ _))).symm

private theorem traced (w : Plane) (b : Admissible w) (x : ℝ) :
    3 * ‖probe w (trial x (contrast false))‖^2 + ‖probe w (trial x (contrast true))‖^2 =
      6 * mass w * (mass w - 2*x)^2 := by
  have e (z : Plane) : probe w (trial x z) = (Q w - 2*x) * dot z w := by
    rw [formula]
    simp [trial,dot]
    ring
  rw [e,e,real_metric _ b]
  obtain ⟨p,q,rfl,_⟩ := b
  rw [real_mass]
  generalize ht : p^2+q^2+(-p-q)^2 = t
  simp only [norm_mul,mul_pow]
  norm_num [contrast,dot,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  rw [← ht]
  ring

include a h n
/-- Even nonsymmetric optimal lists have the same radial counts. -/
theorem radialCounts :
    (Finset.univ.filter (fun i => mass (v i) = 2)).card = 588*k ∧
    (Finset.univ.filter (fun i => mass (v i) = 8)).card = 78*k := by
  let m := (Finset.univ.filter (fun i => mass (v i) = 2)).card
  let l := (Finset.univ.filter (fun i => mass (v i) = 8)).card
  have split (f : ℝ → ℝ) : ∑ i, f (mass (v i)) = m * f 2 + l * f 8 := by
    dsimp only [m,l]
    rw [← nsmul_eq_mul,← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_const,
      Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases circles v a k h n i with e|e <;> norm_num [e]
  have count := split (fun _ => 1)
  simp [n] at count
  have poly (x : ℝ) : 0 ≤ (12*m+48*l-3456*k)*(x*x) +
      (-96*m+192*l+41472*k)*x + 0 := by
    let t := (6-x)/2
    have p := add_le_add (mul_le_mul_of_nonneg_left (h (trial t (contrast false)))
      (show (0:ℝ) ≤ 3 by norm_num)) (h (trial t (contrast true)))
    rw [Finset.mul_sum,← Finset.sum_add_distrib,(trial_exact _ _).1,(trial_exact _ _).1] at p
    simp_rw [fun i => traced _ (a i) t] at p
    rw [split (fun z => 6*z*(z-2*t)^2)] at p
    have u : mass (contrast false) = 2 := by norm_num [contrast,mass,xyz,Fin.sum_univ_succ]
    have w : mass (contrast true) = 6 := by
      norm_num [contrast,mass,xyz,Fin.sum_univ_succ,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    rw [u,w] at p
    unfold t at p
    linarith
  have z := discrim_le_zero poly
  rw [discrim,mul_zero,sub_zero] at z
  have linear := sq_eq_zero_iff.mp (le_antisymm z (sq_nonneg _))
  change m = 588*k ∧ l = 78*k
  constructor
  · have : (m : ℝ) = 588*k := by linarith
    exact_mod_cast this
  have : (l : ℝ) = 78*k := by linarith
  exact_mod_cast this

end Incidence.Three.Design
