module

public import CRT.Algebraic.Observation.HeatModes

/-!
# A sharp schedule switch at fixed physical time

The reference is four nodal Euler steps. Halfway errors have weight one
fifth and the final mean has weight one. `sharp` tests a tolerance over
the entire initial box. `fast_iff` turns this into a mesh-only decision.
-/

@[expose] public section
noncomputable section
namespace Incidence.HeatAtlas

/-- Two halfway tolerances and a final mean tolerance. -/
def close (b : ℝ) (p q : (ℝ × ℝ) × ℝ) : Prop :=
  |p.1.1-q.1.1| ≤ 5*b ∧ |p.1.2-q.1.2| ≤ 5*b ∧ |p.2-q.2| ≤ b

/-- A positive schedule that meets the requested accuracy for all
initial data with unit bounds on the two mode amplitudes. -/
def meets (m : Mesh) (k : ℕ) (b : ℝ) : Prop :=
  1 ≤ k ∧ ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
    close b (solve m k (nodes u v)) (full m 2 (nodes u v))

/-- Magnitude of the final even-mode discrepancy at unit amplitude. -/
def gap (x : ℝ) := x^2 * (2-4*x+x^2)

/-- Common target, independent of mesh and schedule. -/
def tolerance := gap (1/5)

private theorem errors (m : Mesh) (u v : ℝ) :
    let p := solve m 1 (nodes u v)
    let q := full m 2 (nodes u v)
    p.1.1-q.1.1 = -(m.x^2*u) - m.y^2*v ∧
    p.1.2-q.1.2 = -(m.x^2*u) + m.y^2*v ∧
    p.2-q.2 = -(gap m.x*u) := by
  rw [faithful]
  norm_num only [full, Function.iterate_succ_apply', Function.iterate_zero_apply, modes]
  simp only [nodes, mean, gain, gap, Nat.cast_ofNat, Nat.cast_one]
  constructor
  · ring
  · constructor <;> ring

private theorem amp (x u : ℝ) (hu : |u| ≤ 1) : |x^2*u| ≤ x^2 := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
  exact mul_le_of_le_one_right (sq_nonneg _) hu

/-- The discrepancy is attained, not merely a sufficient budget.
The full midpoint request is controlled at the same tolerance. -/
theorem sharp (m : Mesh) (b : ℝ) : meets m 1 b ↔ gap m.x ≤ b := by
  constructor
  · intro h
    have e := (h.2 1 0 (by norm_num) (by norm_num)).2.2
    rw [(errors m 1 0).2.2, abs_neg, mul_one] at e
    exact (le_abs_self _).trans e
  · intro h
    obtain ⟨hx, ax, xy, hy⟩ := rates m
    have pos : m.x^2 ≤ gap m.x := by
      unfold gap
      exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [sq_nonneg m.x])
    have gp := (sq_nonneg _).trans pos
    refine ⟨le_rfl, ?_⟩
    intro u v hu hv
    obtain ⟨e,f,g⟩ := errors m u v
    unfold close
    rw [e,f,g, abs_neg (gap _ * _), abs_mul (gap _), abs_of_nonneg gp]
    have sum : |-(m.x^2*u)| + |m.y^2*v| ≤ 5*b := by
      rw [abs_neg]
      have q : m.y^2 ≤ (2*m.x)^2 := by gcongr; linarith
      linarith [amp m.x u hu, amp m.y v hv]
    exact ⟨(abs_sub _ _).trans sum, (abs_add_le _ _).trans sum,
      (mul_le_of_le_one_right gp hu).trans h⟩

/-- The exact threshold can be tested using the supplied even rate.
At equality the cheaper schedule succeeds. -/
theorem fast_iff (m : Mesh) : meets m 1 tolerance ↔ m.x ≤ 1/5 := by
  rw [sharp, tolerance]
  obtain ⟨hx, ax, -⟩ := rates m
  let q := m.x^3 + m.x * (31/25 - 19/5*m.x) + 31/125
  have p : 0 < q := by
    have : 0 < 31/25 - 19/5*m.x := by linarith
    unfold q
    positivity
  have e : gap m.x - gap (1/5) = (m.x - 1/5)*q := by unfold gap q; ring
  rw [← sub_nonpos, e]
  exact ⟨fun h => le_of_not_gt fun a =>
    (mul_pos (sub_pos.mpr a) p).not_ge h,
    fun h => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) p.le⟩

/-- Two steps per half exactly reproduce the reference on every input. -/
theorem safe (m : Mesh) : meets m 2 tolerance := by
  have h : 0 ≤ tolerance := by norm_num [tolerance, gap]
  refine ⟨by decide, fun u v _ _ => ?_⟩
  rw [faithful]
  simp [close, h, mul_nonneg (by norm_num : (0:ℝ) ≤ 5) h]

/-- A least count over all positive equal schedules per half. No error
monotonicity in the count is assumed. -/
theorem least (m : Mesh) :
    IsLeast {k | meets m k tolerance} (if m.x ≤ 1/5 then 1 else 2) := by
  split
  · rename_i h
    exact ⟨(fast_iff m).mpr h, fun _ hk => hk.1⟩
  · rename_i h
    refine ⟨safe m, ?_⟩
    intro k hk
    have h1 : 1 ≤ k := hk.1
    have h2 : k ≠ 1 := by rintro rfl; exact h ((fast_iff m).mp hk)
    change 2 ≤ k
    omega

/-- Both decisions occur on this family, so a constant fast schedule fails. -/
theorem witnesses :
    (∃ m : Mesh, m.x ≤ 1/5) ∧ (∃ m : Mesh, ¬ m.x ≤ 1/5) := by
  exact ⟨⟨⟨1/4, by norm_num, le_rfl⟩, by norm_num [Mesh.x]⟩,
    ⟨⟨1/6, le_rfl, by norm_num⟩, by norm_num [Mesh.x]⟩⟩

end Incidence.HeatAtlas
