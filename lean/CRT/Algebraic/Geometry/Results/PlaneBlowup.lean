module

public import CRT.Algebraic.Geometry.ProjectivePrograms

@[expose] public section

namespace Incidence.PlaneBlowup

/-- Nonzero homogeneous coordinates for a direction. -/
abbrev DirectionVector := {p : ℂ × ℂ // p.1 ≠ 0 ∨ p.2 ≠ 0}

def directionSetoid : Setoid DirectionVector where
  r p q := p.val.1 * q.val.2 = p.val.2 * q.val.1
  iseqv := by
    constructor
    · intro p
      exact mul_comm _ _
    · intro p q h
      change p.val.1 * q.val.2 = p.val.2 * q.val.1 at h
      calc
        _ = p.val.2 * q.val.1 := mul_comm _ _
        _ = p.val.1 * q.val.2 := h.symm
        _ = _ := mul_comm _ _
    · intro p q w hp hq
      change p.val.1 * q.val.2 = p.val.2 * q.val.1 at hp
      change q.val.1 * w.val.2 = q.val.2 * w.val.1 at hq
      rcases q.property with h | h
      · apply mul_left_cancel₀ h
        linear_combination p.val.1 * hq + w.val.1 * hp
      · apply mul_left_cancel₀ h
        linear_combination p.val.2 * hq + w.val.2 * hp

/-- The projective line of directions used in the incidence surface. -/
def Direction := Quotient directionSetoid

def direction (a b : ℂ) (h : a ≠ 0 ∨ b ≠ 0) : Direction :=
  Quotient.mk directionSetoid ⟨(a, b), h⟩

theorem direction_eq_iff {a b c d : ℂ} {h : a ≠ 0 ∨ b ≠ 0} {k : c ≠ 0 ∨ d ≠ 0} :
    direction a b h = direction c d k ↔ a * d = b * c :=
  ⟨fun he => Quotient.exact he, fun he => Quotient.sound (s := directionSetoid) he⟩

/-- The quotient identifies precisely nonzero scalar multiples. -/
theorem direction_eq_iff_scale {a b c d : ℂ} {h : a ≠ 0 ∨ b ≠ 0} {k : c ≠ 0 ∨ d ≠ 0} :
    direction a b h = direction c d k ↔ ∃ c₀ : ℂ, c₀ ≠ 0 ∧ a = c₀ * c ∧ b = c₀ * d := by
  rw [direction_eq_iff]
  constructor
  · intro he
    rcases k with hc | hd
    · have ha : a ≠ 0 := by
        intro hz
        have hb : b = 0 := (mul_eq_zero.mp (by simpa [hz] using he.symm)).resolve_right hc
        exact h.elim (fun hn => hn hz) (fun hn => hn hb)
      refine ⟨a / c, div_ne_zero ha hc, by field_simp, ?_⟩
      calc
        b = a * d / c := by rw [eq_div_iff hc]; exact he.symm
        _ = a / c * d := by ring
    · have hb : b ≠ 0 := by
        intro hz
        have ha : a = 0 := (mul_eq_zero.mp (by simpa [hz] using he)).resolve_right hd
        exact h.elim (fun hn => hn ha) (fun hn => hn hz)
      refine ⟨b / d, div_ne_zero hb hd, ?_, by field_simp⟩
      calc
        a = b * c / d := (eq_div_iff hd).mpr he
        _ = b / d * c := by ring
  · rintro ⟨c₀, _, rfl, rfl⟩
    ring

def Incident (x y : ℂ) (D : Direction) : Prop :=
  Quotient.liftOn D (fun p => x * p.val.2 = y * p.val.1) (by
    intro p q h
    have hclass : direction p.val.1 p.val.2 p.property =
        direction q.val.1 q.val.2 q.property := Quotient.sound h
    obtain ⟨c₀, hc₀, h₁, h₂⟩ := direction_eq_iff_scale.mp hclass
    apply propext
    rw [h₁, h₂]
    constructor
    · intro he
      apply mul_left_cancel₀ hc₀
      linear_combination he
    · intro he
      linear_combination c₀ * he)

@[simp] theorem incident_direction (x y a b : ℂ) (h : a ≠ 0 ∨ b ≠ 0) :
    Incident x y (direction a b h) ↔ x * b = y * a := Iff.rfl

theorem incident_scale {x y : ℂ} {D : Direction} (h : Incident x y D) (c : ℂ) :
    Incident (c * x) (c * y) D := by
  revert h
  refine Quotient.inductionOn D ?_
  intro d h
  change x * d.val.2 = y * d.val.1 at h
  change (c * x) * d.val.2 = (c * y) * d.val.1
  rw [mul_assoc, mul_assoc, h]

/-- Incidence points retain the actual direction as part of the state. -/
structure Point where
  x : ℂ
  y : ℂ
  reading : Direction
  incident : Incident x y reading

private theorem point_ext {p q : Point} (hx : p.x = q.x) (hy : p.y = q.y)
    (hd : p.reading = q.reading) : p = q := by
  cases p
  cases q
  cases hx
  cases hy
  cases hd
  rfl

def projection (p : Point) : ℂ × ℂ := (p.x, p.y)

theorem fibre_off_origin {x y : ℂ} (h : x ≠ 0 ∨ y ≠ 0) (D : Direction) :
    Incident x y D ↔ D = direction x y h := by
  refine Quotient.inductionOn D ?_
  intro p
  change Incident x y (direction p.val.1 p.val.2 p.property) ↔
    direction p.val.1 p.val.2 p.property = direction x y h
  rw [incident_direction, direction_eq_iff, mul_comm x, mul_comm y, eq_comm]

theorem fibre_at_origin (D : Direction) : Incident 0 0 D := by
  refine Quotient.inductionOn D ?_
  intro p
  change 0 * p.val.2 = 0 * p.val.1
  simp

/-- Every direction is an exceptional point, and the direction distinguishes
points in the entire fibre of the origin. -/
def exceptionalFibre : {p : Point // projection p = (0, 0)} ≃ Direction where
  toFun p := p.val.reading
  invFun D := ⟨⟨0, 0, D, fibre_at_origin D⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨x, y, D, hD⟩, h⟩
    change (x, y) = (0, 0) at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  right_inv _ := rfl

def chartX (s u : ℂ) : Point :=
  ⟨s, s * u, direction 1 u (Or.inl one_ne_zero), by simp⟩

def chartY (v t : ℂ) : Point :=
  ⟨v * t, t, direction v 1 (Or.inr one_ne_zero), by simp [mul_comm]⟩

private theorem chartX_direction_inj {u w : ℂ}
    (h : direction 1 u (Or.inl one_ne_zero) = direction 1 w (Or.inl one_ne_zero)) :
    u = w := by simpa using (direction_eq_iff.mp h).symm

private theorem chartY_direction_inj {v w : ℂ}
    (h : direction v 1 (Or.inr one_ne_zero) = direction w 1 (Or.inr one_ne_zero)) :
    v = w := by simpa using (direction_eq_iff.mp h)

theorem chartX_injective : Function.Injective (fun z : ℂ × ℂ => chartX z.1 z.2) := by
  intro z w h
  exact Prod.ext (congrArg Point.x h) (chartX_direction_inj (congrArg Point.reading h))

theorem chartY_injective : Function.Injective (fun z : ℂ × ℂ => chartY z.1 z.2) := by
  intro z w h
  exact Prod.ext (chartY_direction_inj (congrArg Point.reading h)) (congrArg Point.y h)

theorem chartX_of_first_nonzero {x y a b : ℂ} (ha : a ≠ 0)
    (h : Incident x y (direction a b (Or.inl ha))) :
    chartX x (b / a) = ⟨x, y, direction a b (Or.inl ha), h⟩ := by
  have he := (incident_direction ..).mp h
  have hy : x * (b / a) = y := by
    rw [← mul_div_assoc, div_eq_iff ha]
    exact he
  have hD : direction 1 (b / a) (Or.inl one_ne_zero) = direction a b (Or.inl ha) :=
    direction_eq_iff.mpr (by simpa using (div_mul_cancel₀ b ha).symm)
  exact point_ext rfl hy hD

theorem chartY_of_second_nonzero {x y a b : ℂ} (hb : b ≠ 0)
    (h : Incident x y (direction a b (Or.inr hb))) :
    chartY (a / b) y = ⟨x, y, direction a b (Or.inr hb), h⟩ := by
  have he := (incident_direction ..).mp h
  have hx : a / b * y = x := by
    rw [mul_comm, ← mul_div_assoc, div_eq_iff hb]
    exact he.symm
  have hD : direction (a / b) 1 (Or.inr one_ne_zero) = direction a b (Or.inr hb) :=
    direction_eq_iff.mpr (by simpa using div_mul_cancel₀ a hb)
  exact point_ext hx rfl hD

theorem chart_cover (p : Point) :
    (∃ s u, chartX s u = p) ∨ (∃ v t, chartY v t = p) := by
  obtain ⟨x, y, D, hD⟩ := p
  revert hD
  refine Quotient.inductionOn D ?_
  intro q h
  rcases q.property with ha | hb
  · exact Or.inl ⟨x, q.val.2 / q.val.1, chartX_of_first_nonzero ha h⟩
  · exact Or.inr ⟨q.val.1 / q.val.2, y, chartY_of_second_nonzero hb h⟩

/-- Equality on the overlap gives the transition and its inverse. -/
theorem chart_overlap {s u v t : ℂ} :
    chartX s u = chartY v t ↔ u * v = 1 ∧ t = s * u := by
  constructor
  · intro h
    have hD : direction 1 u (Or.inl one_ne_zero) = direction v 1 (Or.inr one_ne_zero) :=
      congrArg Point.reading h
    exact ⟨by simpa using (direction_eq_iff.mp hD).symm, (congrArg Point.y h).symm⟩
  · rintro ⟨huv, rfl⟩
    have hD : direction 1 u (Or.inl one_ne_zero) = direction v 1 (Or.inr one_ne_zero) :=
      direction_eq_iff.mpr (by simp [huv])
    have he : v * (s * u) = s := by linear_combination s * huv
    exact point_ext he.symm rfl hD

theorem chart_transition {s u v t : ℂ} :
    chartX s u = chartY v t ↔ u ≠ 0 ∧ v = u⁻¹ ∧ t = s * u := by
  rw [chart_overlap]
  constructor
  · rintro ⟨he, ht⟩
    have hu : u ≠ 0 := by
      intro hz
      simp [hz] at he
    exact ⟨hu, mul_left_cancel₀ hu (he.trans (mul_inv_cancel₀ hu).symm), ht⟩
  · rintro ⟨hu, rfl, ht⟩
    exact ⟨mul_inv_cancel₀ hu, ht⟩

theorem chart_transition_inverse {s u v t : ℂ} :
    chartX s u = chartY v t ↔ v ≠ 0 ∧ u = v⁻¹ ∧ s = v * t := by
  rw [chart_overlap]
  constructor
  · rintro ⟨he, rfl⟩
    have hv : v ≠ 0 := by
      intro hz
      simp [hz] at he
    refine ⟨hv, mul_right_cancel₀ hv (he.trans (inv_mul_cancel₀ hv).symm), ?_⟩
    linear_combination -s * he
  · rintro ⟨hv, rfl, rfl⟩
    refine ⟨inv_mul_cancel₀ hv, ?_⟩
    rw [mul_right_comm, mul_inv_cancel₀ hv, one_mul]

@[simp] theorem chartX_exceptional (s u : ℂ) : projection (chartX s u) = (0, 0) ↔ s = 0 := by
  exact ⟨fun h => congrArg Prod.fst h, fun h => by subst s; simp [projection, chartX]⟩

@[simp] theorem chartY_exceptional (v t : ℂ) : projection (chartY v t) = (0, 0) ↔ t = 0 := by
  exact ⟨fun h => congrArg Prod.snd h, fun h => by subst t; simp [projection, chartY]⟩

instance : TopologicalSpace Direction :=
  inferInstanceAs (TopologicalSpace (Quotient directionSetoid))

instance : T1Space Direction where
  t1 D := by
    refine Quotient.inductionOn D ?_
    intro q
    apply (isQuotientMap_quotient_mk' (s := directionSetoid)).isCoinducing.isClosed_preimage.mp
    have hc : Continuous (fun p : DirectionVector => p.val.1) := continuous_fst.comp continuous_subtype_val
    have hd : Continuous (fun p : DirectionVector => p.val.2) := continuous_snd.comp continuous_subtype_val
    convert isClosed_eq (hc.mul continuous_const) (hd.mul continuous_const) using 1
    ext p
    exact direction_eq_iff (a := p.val.1) (b := p.val.2) (c := q.val.1) (d := q.val.2)

private theorem value_at_zero_of_axis {f : ℂ → Direction} (hf : Continuous f)
    (D : Direction) (h : ∀ z ≠ 0, f z = D) : f 0 = D := by
  have hc : IsClosed (f ⁻¹' {D}) := isClosed_singleton.preimage hf
  have hs : ({0}ᶜ : Set ℂ) ⊆ f ⁻¹' {D} := fun z hz => h z hz
  exact hc.closure_subset_iff.mpr hs (dense_compl_singleton (0 : ℂ) 0)

/-- The two coordinate axes give distinct forced limits for a putative
continuous extension of the original projective reading. -/
theorem no_continuous_extension :
    ¬ ∃ f : ℂ × ℂ → Direction, Continuous f ∧
      ∀ x y (h : x ≠ 0 ∨ y ≠ 0), f (x, y) = direction x y h := by
  rintro ⟨f, hf, h⟩
  have hx : f (0, 0) = direction 1 0 (Or.inl one_ne_zero) :=
    value_at_zero_of_axis (f := fun z => f (z, 0)) (hf.comp (continuous_id.prodMk continuous_const))
      _ (fun z hz => (h z 0 (Or.inl hz)).trans (direction_eq_iff.mpr (by simp)))
  have hy : f (0, 0) = direction 0 1 (Or.inr one_ne_zero) :=
    value_at_zero_of_axis (f := fun z => f (0, z)) (hf.comp (continuous_const.prodMk continuous_id))
      _ (fun z hz => (h 0 z (Or.inr hz)).trans (direction_eq_iff.mpr (by simp)))
  have he := direction_eq_iff.mp (hx.symm.trans hy)
  norm_num at he

end Incidence.PlaneBlowup
