module

public import CRT.Algebraic.Observation.DirichletTrace

/-!
# Optimal recovery on a seminorm ball

Use `radius` to produce an extremal field and `minimax` to convert
any such certificate into a sharp bound over arbitrary decoders. Even a
nonlinear rule has to give the same answer on opposite invisible fields.
-/

@[expose] public section
noncomputable section
namespace Incidence.Dirichlet

/-- The same prediction at opposite target values pays at least their
squared magnitude on one of them. -/
theorem opposite {a b r : ℝ} (h : (b-a)^2 ≤ r) (k : (b- -a)^2 ≤ r) : a^2 ≤ r := by
  nlinarith [sq_nonneg b]

variable {X Y H : Type} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  (D : X →ₗ[ℝ] H) (P : X →ₗ[ℝ] Y) (f : X →ₗ[ℝ] ℝ)

omit [FiniteDimensional ℝ H] in
/-- A zero-cost displacement can be subtracted from an attainable lift
exactly when its energy equals the trace. -/
theorem excess {u : Y → X} (h : Split (fun z => ‖D z‖^2) P u) (x : X) :
    ‖D x‖^2 = trace (fun z => ‖D z‖^2) P (P x) + ‖D (x - u (P x))‖^2 := by
  rw [h.value (fun _ => sq_nonneg _)]
  exact (h x).2

/-- The null directions on the boundary are exactly visible images of
null fields, even if neither the field nor the observation is anchored. -/
theorem trace_zero (x : X) :
    trace (fun z => ‖D z‖^2) P (P x) = 0 ↔ ∃ z, P z = P x ∧ D z = 0 := by
  obtain ⟨u, h⟩ := split D P
  constructor
  · rw [h.value (fun _ => sq_nonneg _)]
    intro e
    exact ⟨_, (h x).1, norm_eq_zero.mp (sq_eq_zero_iff.mp e)⟩
  · rintro ⟨z, hz, dz⟩
    rw [← hz]
    have a := excess D P h z
    rw [dz, norm_zero] at a
    rw [h.value (fun _ => sq_nonneg _)] at a ⊢
    nlinarith [sq_nonneg ‖D (u (P z))‖, sq_nonneg ‖D (z - u (P z))‖]

/-- Grounded unit ball tested only along the target. -/
def errors : Set ℝ := {c | ∃ z, P z = 0 ∧ ‖D z‖^2 ≤ 1 ∧ (f z)^2 = c}

/-- Energy needed for unit voltage at the query and zero at the pins.
Used when this datum is feasible. -/
def capacity := trace (fun z => ‖D z‖^2) (P.prod f) (0, 1)

/-- With a possible nonzero residual and no invisible null obstruction,
the maximum is attained and equals reciprocal capacity. -/
theorem grounded (hn : ∀ z, P z = 0 → D z = 0 → f z = 0)
    (ha : ∃ z, P z = 0 ∧ f z ≠ 0) :
    0 < capacity D P f ∧ IsGreatest (errors D P f) (capacity D P f)⁻¹ := by
  let Q := P.prod f
  obtain ⟨u, hu⟩ := split D Q
  obtain ⟨z, hz, nz⟩ := ha
  have unit (t : X) (ht : P t = 0) (nt : f t ≠ 0) :
      Q ((f t)⁻¹ • t) = (0, 1) := by
    ext <;> simp [Q, ht, nt]
  let w := u (0, 1)
  have hw : Q w = (0, 1) := by
    have e := (hu ((f z)⁻¹ • z)).1
    rw [unit z hz nz] at e
    exact e
  have pw : P w = 0 := congrArg Prod.fst hw
  have fw : f w = 1 := congrArg Prod.snd hw
  have dw : D w ≠ 0 := fun h => one_ne_zero (fw.symm.trans (hn w pw h))
  have pos := norm_pos_iff.mpr dw
  have ec : capacity D P f = ‖D w‖^2 := by
    have e := hu.value (fun _ => sq_nonneg _) w
    rw [hw] at e
    exact e
  rw [ec]
  refine ⟨by positivity, ⟨‖D w‖⁻¹ • w, by simp [pw], ?_, ?_⟩, ?_⟩
  · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_cancel₀ pos.ne']
    norm_num
  · simp [fw, inv_pow]
  · rintro _ ⟨t, ht, et, rfl⟩
    by_cases nt : f t = 0
    · rw [nt, zero_pow (by decide)]
      positivity
    have e := (hu ((f t)⁻¹ • t)).2
    rw [unit t ht nt] at e
    dsimp only at e
    have lo : ‖D w‖^2 ≤ ‖D ((f t)⁻¹ • t)‖^2 := by
      rw [e]
      exact le_add_of_nonneg_right (sq_nonneg _)
    rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
      inv_mul_eq_div] at lo
    rw [le_inv_comm₀ (by positivity) (by positivity)]
    exact (lo.trans ((div_le_div_of_nonneg_right et (sq_nonneg _)))).trans_eq (one_div _)

/-- The other finite case includes a pinned query, whose error is zero. -/
theorem radius (hn : ∀ z, P z = 0 → D z = 0 → f z = 0) :
    ∃ r, IsGreatest (errors D P f) r := by
  by_cases h : ∃ z, P z = 0 ∧ f z ≠ 0
  · exact ⟨_, (grounded D P f hn h).2⟩
  push Not at h
  refine ⟨0, ⟨0, by simp, by simp, by simp⟩, ?_⟩
  rintro _ ⟨z, hz, _, rfl⟩
  simp [h z hz]

/-- The minimum over decoders of a worst squared error bound. The upper
witness evaluates a minimum-energy extension, using only its input data. -/
theorem minimax {r : ℝ} (hr : IsGreatest (errors D P f) r) :
    IsLeast {b : ℝ | ∃ g : Y → ℝ, ∀ x, ‖D x‖^2 ≤ 1 → (g (P x) - f x)^2 ≤ b} r := by
  obtain ⟨u, hu⟩ := split D P
  constructor
  · refine ⟨fun y => f (u y), fun x hx => ?_⟩
    have rem : ‖D (x - u (P x))‖^2 ≤ 1 := by
      have hx' := (hu x).2
      dsimp only at hx'
      rw [hx'] at hx
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans hx
    exact hr.2 ⟨x - u (P x), by rw [map_sub, (hu x).1, sub_self], rem,
      by rw [map_sub, sub_sq_comm]⟩
  · rintro b ⟨g, hg⟩
    obtain ⟨z, hz, h, rfl⟩ := hr.1
    apply opposite (b := g (P z)) (hg z h)
    simpa only [map_neg, hz, neg_zero] using hg (-z) (by simpa using h)

omit [FiniteDimensional ℝ H] in
/-- A null perturbation moving the target rules out *every* finite bound. -/
theorem unbounded (z : X) (hz : P z = 0) (dz : D z = 0) (nz : f z ≠ 0)
    (g : Y → ℝ) (b : ℝ) : ∃ x, ‖D x‖^2 ≤ 1 ∧ b < (g (P x) - f x)^2 := by
  refine ⟨((g 0 + (b+1)) / f z) • z, by simp [dz], ?_⟩
  rw [map_smul, hz, smul_zero, map_smul, smul_eq_mul, div_mul_cancel₀ _ nz]
  nlinarith [sq_nonneg (b + 1/2)]

end Incidence.Dirichlet

namespace Incidence.Dirichlet
open AffineGraph

/-- On a connected graph (expressed as constancy of edgewise constant
fields), one actual pin kills the nullspace. No basepoint value is supplied
separately. The same r is a maximum over grounded fields and a minimum
over all decoders of the pin values. -/
theorem network {V I : Type} [Fintype I] (G : Graph V I) (c : I → ℝ)
    (hc : ∀ i, 0 < c i)
    (conn : ∀ z : V → ℝ, (∀ i, z (G.target i) = z (G.source i)) →
      ∀ v w, z v = z w) (S : Set V) (hs : S.Nonempty) (v : V) :
    ∃ r, IsGreatest {b | ∃ z : V → ℝ, (∀ i ∈ S, z i = 0) ∧ G.energy c z ≤ 1 ∧
      (z v)^2 = b} r ∧
      IsLeast {b | ∃ g : (S → ℝ) → ℝ, ∀ x, G.energy c x ≤ 1 →
        (g (fun i => x i) - x v)^2 ≤ b} r := by
  let P : (V → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun x i => x i, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  let f : (V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj v
  have vanish (z : V → ℝ) : P z = 0 ↔ ∀ i ∈ S, z i = 0 := by
    constructor
    · exact fun h i hi => congrFun h ⟨i, hi⟩
    · exact fun h => funext fun i => h i i.property
  have ee := incidence G c (fun i => (hc i).le)
  have hn (z : V → ℝ) (hz : P z = 0) (hd : gradient G c z = 0) : f z = 0 := by
    have a := ee z
    rw [hd, norm_zero, zero_pow (by decide)] at a
    have d := (pairing_self_zero c _ hc).mp a
    obtain ⟨w, hw⟩ := hs
    exact (conn z (fun i => sub_eq_zero.mp (congrFun d i)) v w).trans ((vanish z).mp hz w hw)
  obtain ⟨r, hr⟩ := radius _ _ _ hn
  refine ⟨r, ?_, ?_⟩
  · simp only [ee, ← vanish]
    exact hr
  · simp only [ee]
    exact minimax _ _ _ hr

end Incidence.Dirichlet
