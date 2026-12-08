module

public import CRT.Algebraic.Geometry.Results.PlaneBlowupPrograms

@[expose] public section

namespace Incidence.KleinianA1

open PlaneBlowup (Direction Incident direction direction_eq_iff incident_direction)

@[ext] structure ConePoint where
  u : ℂ
  w : ℂ
  v : ℂ
  relation : u * v = w ^ 2

def invariantMap (x y : ℂ) : ConePoint :=
  ⟨x ^ 2, x * y, y ^ 2, by ring⟩

theorem invariant_sign (x y : ℂ) : invariantMap (-x) (-y) = invariantMap x y := by
  ext <;> simp [invariantMap]

private theorem exists_square_root (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
    rw [pow_two, ← Complex.exp_add, show Complex.log z / 2 + Complex.log z / 2 = Complex.log z by ring,
      Complex.exp_log hz]

theorem invariant_surjective (p : ConePoint) : ∃ x y, invariantMap x y = p := by
  by_cases hu : p.u = 0
  · have hw : p.w = 0 := by simpa [hu] using p.relation.symm
    obtain ⟨y, hy⟩ := exists_square_root p.v
    exact ⟨0, y, ConePoint.ext (by simpa [invariantMap] using hu.symm)
      (by simpa [invariantMap] using hw.symm) hy⟩
  · obtain ⟨x, hx⟩ := exists_square_root p.u
    have hne : x ≠ 0 := by
      intro he
      apply hu
      simpa [he] using hx.symm
    have hy : (p.w / x) ^ 2 = p.v := by
      rw [div_pow, hx, div_eq_iff hu, mul_comm]
      exact p.relation.symm
    refine ⟨x, p.w / x, ConePoint.ext hx ?_ hy⟩
    change x * (p.w / x) = p.w
    rw [mul_comm, div_mul_cancel₀ _ hne]

/-- On complex points the invariant map has exactly the sign orbits as fibres. -/
theorem invariant_fibres {x y x' y' : ℂ} :
    invariantMap x y = invariantMap x' y' ↔
      (x = x' ∧ y = y') ∨ (x = -x' ∧ y = -y') := by
  constructor
  · intro h
    have hx := sq_eq_sq_iff_eq_or_eq_neg.mp (congrArg ConePoint.u h)
    have hy := sq_eq_sq_iff_eq_or_eq_neg.mp (congrArg ConePoint.v h)
    have hw : x * y = x' * y' := congrArg ConePoint.w h
    by_cases hx' : x' = 0
    · have hx0 : x = 0 := by simpa [hx'] using hx
      rcases hy with hy | hy
      · exact Or.inl ⟨hx0.trans hx'.symm, hy⟩
      · exact Or.inr ⟨by simp [hx0, hx'], hy⟩
    · rcases hx with rfl | hx
      · exact Or.inl ⟨rfl, mul_left_cancel₀ hx' hw⟩
      · refine Or.inr ⟨hx, mul_left_cancel₀ hx' ?_⟩
        rw [hx] at hw
        linear_combination -hw
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact invariant_sign _ _

theorem monomial_sign_value (m n : ℕ) (x y : ℂ) :
    (-x) ^ m * (-y) ^ n = (-1 : ℂ) ^ (m + n) * (x ^ m * y ^ n) := by
  rw [pow_add, ← neg_one_mul x, ← neg_one_mul y, mul_pow, mul_pow]
  ring

theorem monomial_sign_invariant_iff (m n : ℕ) :
    (∀ x y : ℂ, (-x) ^ m * (-y) ^ n = x ^ m * y ^ n) ↔ Even (m + n) := by
  constructor
  · intro h
    rcases Nat.even_or_odd (m + n) with he | ho
    · exact he
    · have he := h 1 1
      rw [monomial_sign_value, ho.neg_one_pow] at he
      norm_num at he
  · intro h x y
    rw [monomial_sign_value, h.neg_one_pow, one_mul]

/-- The square generators suffice for even-even exponents. The mixed
generator accounts for the common parity bit. -/
theorem invariant_monomial_factors (m n : ℕ) (he : Even (m + n)) :
    ∃ a b e : ℕ, e ≤ 1 ∧ ∀ x y : ℂ, x ^ m * y ^ n = (x ^ 2) ^ a * (x * y) ^ e * (y ^ 2) ^ b := by
  obtain ⟨k, hk⟩ := he
  let a := m / 2
  let b := n / 2
  let e := m % 2
  have hm : m = 2 * a + e := by dsimp [a, e]; omega
  have hn : n = 2 * b + e := by dsimp [b, e]; omega
  refine ⟨a, b, e, by dsimp [e]; omega, fun x y => ?_⟩
  rw [hm, hn, pow_add, pow_add, pow_mul, pow_mul, mul_pow]
  ring

/-- The two equations select the common direction of the two rows of the
rank-one symmetric matrix with entries u, w and v. -/
@[ext] structure Point where
  base : ConePoint
  reading : Direction
  first : Incident base.u base.w reading
  second : Incident base.w base.v reading

def chartX (a b : ℂ) : Point :=
  ⟨⟨a, a * b, a * b ^ 2, by ring⟩, direction 1 b (Or.inl one_ne_zero),
    by simp, (incident_direction ..).mpr (by ring)⟩

def chartY (c d : ℂ) : Point :=
  ⟨⟨c * d ^ 2, c * d, c, by ring⟩, direction d 1 (Or.inr one_ne_zero),
    (incident_direction ..).mpr (by ring), by simp⟩

theorem chartX_injective : Function.Injective (fun z : ℂ × ℂ => chartX z.1 z.2) := by
  intro z w h
  have hd : direction 1 z.2 (Or.inl one_ne_zero) = direction 1 w.2 (Or.inl one_ne_zero) :=
    congrArg Point.reading h
  exact Prod.ext (congrArg (fun p : Point => p.base.u) h) (by simpa using (direction_eq_iff.mp hd).symm)

theorem chartY_injective : Function.Injective (fun z : ℂ × ℂ => chartY z.1 z.2) := by
  intro z w h
  have hd : direction z.2 1 (Or.inr one_ne_zero) = direction w.2 1 (Or.inr one_ne_zero) :=
    congrArg Point.reading h
  exact Prod.ext (congrArg (fun p : Point => p.base.v) h) (by simpa using direction_eq_iff.mp hd)

theorem chart_cover (p : Point) :
    (∃ a b, chartX a b = p) ∨ (∃ c d, chartY c d = p) := by
  have h := PlaneBlowup.chart_cover ⟨p.base.u, p.base.w, p.reading, p.first⟩
  rcases h with ⟨a, b, h⟩ | ⟨v, t, h⟩
  · have hd : direction 1 b (Or.inl one_ne_zero) = p.reading := congrArg PlaneBlowup.Point.reading h
    have ha : a = p.base.u := congrArg PlaneBlowup.Point.x h
    have hb : a * b = p.base.w := congrArg PlaneBlowup.Point.y h
    have hv : p.base.w * b = p.base.v := by
      have hs := p.second
      rw [← hd, incident_direction, mul_one] at hs
      exact hs
    refine Or.inl ⟨a, b, Point.ext (ConePoint.ext ha hb ?_) hd⟩
    change a * b ^ 2 = p.base.v
    rw [pow_two, ← mul_assoc, hb, hv]
  · have hd : direction v 1 (Or.inr one_ne_zero) = p.reading := congrArg PlaneBlowup.Point.reading h
    have hu : v * t = p.base.u := congrArg PlaneBlowup.Point.x h
    have hw : t = p.base.w := congrArg PlaneBlowup.Point.y h
    have hv : p.base.w = p.base.v * v := by
      have hs := p.second
      rw [← hd, incident_direction, mul_one] at hs
      exact hs
    refine Or.inr ⟨p.base.v, v, Point.ext (ConePoint.ext ?_ hv.symm rfl) hd⟩
    change p.base.v * v ^ 2 = p.base.u
    rw [pow_two, ← mul_assoc, ← hv, ← hw, mul_comm]
    exact hu

theorem chart_transition {a b c d : ℂ} :
    chartX a b = chartY c d ↔ b ≠ 0 ∧ d = b⁻¹ ∧ c = a * b ^ 2 := by
  constructor
  · intro h
    have hd : direction 1 b (Or.inl one_ne_zero) = direction d 1 (Or.inr one_ne_zero) :=
      congrArg Point.reading h
    have he : b * d = 1 := by simpa using (direction_eq_iff.mp hd).symm
    have hb : b ≠ 0 := by intro hz; simp [hz] at he
    exact ⟨hb, mul_left_cancel₀ hb (he.trans (mul_inv_cancel₀ hb).symm),
      (congrArg (fun p : Point => p.base.v) h).symm⟩
  · rintro ⟨hb, rfl, rfl⟩
    apply Point.ext
    · apply ConePoint.ext
      · change a = (a * b ^ 2) * (b⁻¹) ^ 2
        field_simp
      · change a * b = (a * b ^ 2) * b⁻¹
        field_simp
      · rfl
    · apply direction_eq_iff.mpr
      simp [hb]

/-- Every nonsingular base point determines its unique direction. -/
theorem fibre_unique {p q : Point} (h : p.base = q.base)
    (hne : p.base.u ≠ 0 ∨ p.base.w ≠ 0 ∨ p.base.v ≠ 0) : p = q := by
  apply Point.ext h
  by_cases hfirst : p.base.u ≠ 0 ∨ p.base.w ≠ 0
  · have hq := q.first
    rw [← h] at hq
    exact ((PlaneBlowup.fibre_off_origin hfirst _).mp p.first).trans
      ((PlaneBlowup.fibre_off_origin hfirst _).mp hq).symm
  · have hlast : p.base.w ≠ 0 ∨ p.base.v ≠ 0 := hne.resolve_left (fun hu => hfirst (Or.inl hu))
    have hq := q.second
    rw [← h] at hq
    exact ((PlaneBlowup.fibre_off_origin hlast _).mp p.second).trans
      ((PlaneBlowup.fibre_off_origin hlast _).mp hq).symm

def vertex : ConePoint := ⟨0, 0, 0, by simp⟩

theorem projection_surjective (p : ConePoint) : ∃ q : Point, q.base = p := by
  by_cases hu : p.u = 0
  · have hw : p.w = 0 := by simpa [hu] using p.relation.symm
    exact ⟨chartY p.v 0, by ext <;> simp [chartY, hu, hw]⟩
  · refine ⟨chartX p.u (p.w / p.u), ConePoint.ext rfl ?_ ?_⟩
    · change p.u * (p.w / p.u) = p.w
      rw [mul_comm, div_mul_cancel₀ _ hu]
    · change p.u * ((p.w / p.u) ^ 2) = p.v
      rw [div_pow, ← p.relation]
      field_simp

@[simp] theorem chartX_exceptional (a b : ℂ) : (chartX a b).base = vertex ↔ a = 0 := by
  exact ⟨fun h => congrArg ConePoint.u h, fun h => by subst a; ext <;> simp [chartX, vertex]⟩

@[simp] theorem chartY_exceptional (c d : ℂ) : (chartY c d).base = vertex ↔ c = 0 := by
  exact ⟨fun h => congrArg ConePoint.v h, fun h => by subst c; ext <;> simp [chartY, vertex]⟩

def exceptionalFibre : {p : Point // p.base = vertex} ≃ Direction where
  toFun p := p.val.reading
  invFun D := ⟨⟨vertex, D, PlaneBlowup.fibre_at_origin D, PlaneBlowup.fibre_at_origin D⟩, rfl⟩
  left_inv p := Subtype.ext (Point.ext p.property.symm rfl)
  right_inv _ := rfl

/-- Preserve the actual projective direction while applying the quadratic
invariants to the base point of the plane blow-up. -/
def liftedInvariant (p : PlaneBlowup.Point) : Point where
  base := invariantMap p.x p.y
  reading := p.reading
  first := by simpa [invariantMap, pow_two] using PlaneBlowup.incident_scale p.incident p.x
  second := by
    simpa [invariantMap, pow_two, mul_comm p.y p.x] using PlaneBlowup.incident_scale p.incident p.y

/-- In the first chart the transverse coordinate squares and the direction
coordinate stays fixed. -/
theorem invariant_chartX (s b : ℂ) :
    liftedInvariant (PlaneBlowup.chartX s b) = chartX (s ^ 2) b := by
  refine Point.ext ?_ rfl
  ext <;> simp [liftedInvariant, invariantMap, PlaneBlowup.chartX, chartX] <;> ring

theorem invariant_chartY (b t : ℂ) :
    liftedInvariant (PlaneBlowup.chartY b t) = chartY (t ^ 2) b := by
  refine Point.ext ?_ rfl
  ext <;> simp [liftedInvariant, invariantMap, PlaneBlowup.chartY, chartY] <;> ring

theorem lifted_invariant_surjective : Function.Surjective liftedInvariant := by
  intro p
  rcases chart_cover p with ⟨a, b, rfl⟩ | ⟨c, d, rfl⟩
  · obtain ⟨s, hs⟩ := exists_square_root a
    exact ⟨PlaneBlowup.chartX s b, (invariant_chartX s b).trans (congrArg (fun a => chartX a b) hs)⟩
  · obtain ⟨t, ht⟩ := exists_square_root c
    exact ⟨PlaneBlowup.chartY d t, (invariant_chartY d t).trans (congrArg (fun c => chartY c d) ht)⟩

end Incidence.KleinianA1
