module

public import CRT.Analytic.EML.Results.DiskPower

@[expose] public section

namespace Incidence.EMLCircuit

open Complex

variable {V Scalar : Type*} [Fintype V]

/-- The overlap with the disk pulled back by the exponential period is open
and contains its midpoint when the radius strictly exceeds pi. -/
theorem disk_period_overlap {r : ℝ} (hr : Real.pi < r) :
    IsOpen {z : ℂ | z ∈ oneDisk r ∧ z + 2 * (Real.pi : ℂ) * I ∈ oneDisk r} ∧
    (1 - (Real.pi : ℂ) * I) ∈
      {z : ℂ | z ∈ oneDisk r ∧ z + 2 * (Real.pi : ℂ) * I ∈ oneDisk r} := by
  have ho : IsOpen (oneDisk r) := by
    have he : oneDisk r = Metric.ball (1 : ℂ) r := by
      ext z
      simp only [oneDisk, Set.mem_ofPred_eq, Metric.mem_ball, Complex.dist_eq]
    rw [he]
    exact Metric.isOpen_ball
  refine ⟨ho.inter (ho.preimage (continuous_id.add continuous_const)), ?_⟩
  change ‖1 - (Real.pi : ℂ) * I - 1‖ < r ∧
    ‖1 - (Real.pi : ℂ) * I + 2 * (Real.pi : ℂ) * I - 1‖ < r
  have hn : ‖(Real.pi : ℂ) * I‖ = Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  constructor
  · rw [show 1 - (Real.pi : ℂ) * I - 1 = -((Real.pi : ℂ) * I) by ring, norm_neg, hn]
    exact hr
  · rw [show 1 - (Real.pi : ℂ) * I + 2 * (Real.pi : ℂ) * I - 1 = (Real.pi : ℂ) * I by ring, hn]
    exact hr

/-- For positive powers, moving slightly above the midpoint gives two
points in the overlap with distinct moduli and hence distinct powers. -/
private theorem power_ne_on_period_overlap {r : ℝ} (hr : Real.pi < r)
    {m : ℕ} (hm : 0 < m) :
    ∃ z ∈ oneDisk r, z + 2 * (Real.pi : ℂ) * I ∈ oneDisk r ∧
      z ^ m ≠ (z + 2 * (Real.pi : ℂ) * I) ^ m := by
  let t := min (r - Real.pi) Real.pi / 2
  have ht : 0 < t := by positivity
  have htπ : t < Real.pi := by
    dsimp [t]
    linarith [min_le_right (r - Real.pi) Real.pi, Real.pi_pos]
  have htr : Real.pi + t < r := by
    dsimp [t]
    linarith [min_le_left (r - Real.pi) Real.pi]
  let z : ℂ := 1 + ((t - Real.pi : ℝ) : ℂ) * I
  let w : ℂ := 1 + ((t + Real.pi : ℝ) : ℂ) * I
  have hw : z + 2 * (Real.pi : ℂ) * I = w := by
    dsimp [z, w]
    push_cast
    ring
  refine ⟨z, ?_, ?_⟩
  · change ‖z - 1‖ < r
    rw [show z - 1 = ((t - Real.pi : ℝ) : ℂ) * I by dsimp [z]; ring]
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr htπ)]
    linarith
  · rw [hw]
    constructor
    · change ‖w - 1‖ < r
      rw [show w - 1 = ((t + Real.pi : ℝ) : ℂ) * I by dsimp [w]; ring]
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (add_pos ht Real.pi_pos)]
      linarith
    · have hnorm : ‖z‖ < ‖w‖ := by
        apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
        rw [Complex.sq_norm, Complex.sq_norm]
        simp [z, w, normSq_apply]
        nlinarith [mul_pos ht Real.pi_pos]
      intro he
      have he' := congrArg (fun u : ℂ => ‖u‖) he
      simp only [norm_pow] at he'
      exact (pow_lt_pow_left₀ hnorm (norm_nonneg _) hm.ne').ne he'

/-- The sharp obstruction holds for every fixed valuation of the scalar leaves. -/
theorem not_represents_diskPower {r : ℝ} (hr : Real.pi < r) {n : ℕ} (hn : 0 < n)
    (C : EMLCircuit V Scalar) (s : Scalar → ℂ) :
    ¬ C.Represents s (oneDisk r) (fun z => z ^ (2 ^ n : ℕ)) := by
  intro h
  have hzero : (0 : ℂ) ∈ oneDisk r := by
    simpa [oneDisk] using (show 1 < r by linarith [Real.two_le_pi])
  cases ho : C.dag.node C.output with
  | input a =>
    have hneg : (-1 : ℂ) ∈ oneDisk r := by
      change ‖(-1 : ℂ) - 1‖ < r
      rw [show (-1 : ℂ) - 1 = -(2 : ℂ) by ring]
      simpa using (Real.two_le_pi.trans_lt hr)
    have hp := h (-1) hneg
    rw [eval, C.evalAt_input ho] at hp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    change some (-1 : ℂ) = some ((-1 : ℂ) ^ (2 ^ k.succ : ℕ)) at hp
    rw [pow_succ, Nat.mul_comm (2 ^ k) 2, pow_mul] at hp
    norm_num at hp
  | scalar a =>
    have hone : (1 : ℂ) ∈ oneDisk r := by simpa [oneDisk] using (Real.pi_pos.trans hr)
    have h₀ := h 0 hzero
    have h₁ := h 1 hone
    rw [eval, C.evalAt_scalar ho] at h₀ h₁
    have hp : (0 : ℂ) ^ (2 ^ n : ℕ) = 0 := zero_pow (by positivity)
    simp [hp] at h₀ h₁
    exact zero_ne_one (h₀.symm.trans h₁)
  | gate g k =>
    obtain ⟨z, hz, hw, hne⟩ := power_ne_on_period_overlap hr
      (show 0 < (2 ^ n : ℕ) by positivity)
    have he := C.evalAt_eq_of_exp_eq h.definedOn hzero hz hw
      (exp_periodic z).symm C.output_reachable (fun a ha => by rw [ho] at ha; cases ha)
    change C.eval s z = C.eval s (z + 2 * (Real.pi : ℂ) * I) at he
    rw [h z hz, h _ hw] at he
    exact hne (Option.some.inj he)

/-- Existence with arbitrary fixed complex scalar values on the open disk. -/
theorem exists_diskPower_iff {r : ℝ} (_hr : 0 < r) {n : ℕ} (hn : 0 < n) :
    (∃ (V Scalar : Type) (finite : Fintype V) (C : @EMLCircuit V Scalar finite)
      (s : Scalar → ℂ), C.Represents s (oneDisk r) (fun z => z ^ (2 ^ n : ℕ))) ↔ r ≤ Real.pi := by
  refine ⟨?_, fun hπ => ?_⟩
  · rintro ⟨V, Scalar, finite, C, s, h⟩
    exact le_of_not_gt (fun hπ => not_represents_diskPower hπ hn C s h)
  · let d := diskPower r hπ n
    exact ⟨d.Vertex, Unit, d.finite, d.circuit, scalarOne, d.represents.2⟩

/-- Existence when every scalar leaf has value one. -/
theorem exists_constantOne_diskPower_iff {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) :
    (∃ (V : Type) (finite : Fintype V) (C : @EMLCircuit V Unit finite),
      C.RepresentsConstantOne scalarOne (oneDisk r) (fun z => z ^ (2 ^ n : ℕ))) ↔ r ≤ Real.pi := by
  refine ⟨?_, fun hπ => ?_⟩
  · rintro ⟨V, finite, C, h⟩
    exact (exists_diskPower_iff hr hn).mp ⟨V, Unit, finite, C, scalarOne, h.2⟩
  · let d := diskPower r hπ n
    exact ⟨d.Vertex, d.finite, d.circuit, d.represents⟩

end Incidence.EMLCircuit
