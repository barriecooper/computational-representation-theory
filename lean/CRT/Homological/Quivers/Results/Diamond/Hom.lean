module

public import CRT.Homological.Quivers.Results.Diamond.Representation

@[expose] public section

namespace Incidence.DiamondRepresentation

open Matrix MvPolynomial
open MELMultivariateFiltration ProductWitnessQuiver

/-- The vertex-to-arrow Hom differential for the scalar representation. -/
def coboundary (M N : Representation) : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  LinearMap.pi fun e => N e • LinearMap.proj (source e) - M e • LinearMap.proj (target e)

@[simp] theorem coboundary_apply (M N : Representation) (f : Fin 4 → ℂ) (e : Fin 4) :
    coboundary M N f e = N e * f (source e) - f (target e) * M e := by
  simp [coboundary, mul_comm]

abbrev Hom (M N : Representation) := LinearMap.ker (coboundary M N)

theorem mem_Hom (M N : Representation) (f : Fin 4 → ℂ) : f ∈ Hom M N ↔ Commutes M N f := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h e
    exact sub_eq_zero.mp ((coboundary_apply _ _ _ _).symm.trans (congrFun h e))
  · intro h
    exact funext fun e => (coboundary_apply _ _ _ _).trans (sub_eq_zero.mpr (h e))

theorem actual_commutes (a b : ℂ) (f : Fin 4 → ℂ) :
    Commutes (actual a) (actual b) f ↔ f = (fun _ => f 0) ∧ (a - b) * f 0 = 0 := by
  rw [commutes_iff, actual_eq a, actual_eq b]
  change (1 * f 0 = f 1 * 1 ∧ 1 * f 0 = f 2 * 1 ∧ 1 * f 1 = f 3 * 1 ∧
    -b * f 2 = f 3 * -a) ↔ _
  simp only [one_mul, mul_one]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    have h₀ : f 0 = f 3 := h₁.trans h₃
    refine ⟨funext fun i => ?_, ?_⟩
    · fin_cases i
      · rfl
      · exact h₁.symm
      · exact h₂.symm
      · exact h₀.symm
    · rw [← h₂, ← h₀] at h₄
      linear_combination h₄
  · rintro ⟨hf, h⟩
    rw [hf]
    refine ⟨rfl, rfl, rfl, ?_⟩
    linear_combination h

theorem actual_isomorphic_iff (a b : ℂ) : Isomorphic (actual a) (actual b) ↔ a = b := by
  constructor
  · rintro ⟨f, h, hc⟩
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((actual_commutes a b f).mp hc).2).resolve_right (h 0))
  · rintro rfl
    exact ⟨fun _ => 1, fun _ => one_ne_zero, (actual_commutes a a _).mpr ⟨rfl, by simp⟩⟩

theorem actual_full_isomorphic_iff (a b : ℂ) :
    (∃ f : Fin 4 → ℂ, (∀ i, f i ≠ 0) ∧ FullCommutes a b f) ↔ a = b := by
  simp_rw [fullCommutes_iff]
  exact actual_isomorphic_iff a b

theorem actual_zero_separated {a : ℂ} (ha : a ≠ 0) : ¬ Isomorphic (actual 0) (actual a) := by
  intro h
  have he := isomorphic_zero_iff h 3
  rw [actual_eq 0, actual_eq a] at he
  exact ha (neg_eq_zero.mp (he.mp (by simp)))

noncomputable def actualEndEquiv (a : ℂ) : ℂ ≃ₗ[ℂ] Hom (actual a) (actual a) :=
  LinearEquiv.ofBijective
    ((LinearMap.pi fun _ : Fin 4 => (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).codRestrict _
      (fun z => (mem_Hom _ _ _).mpr ((actual_commutes a a _).mpr ⟨rfl, by simp⟩))) (by
    constructor
    · intro x y h
      exact congrFun (congrArg Subtype.val h) 0
    · intro f
      refine ⟨f.val 0, Subtype.ext ?_⟩
      exact ((actual_commutes a a _).mp ((mem_Hom _ _ _).mp f.property)).1.symm)

theorem actual_hom_finrank (a b : ℂ) :
    Module.finrank ℂ (Hom (actual a) (actual b)) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl, ← (actualEndEquiv a).finrank_eq, Module.finrank_self]
  · have hb : Hom (actual a) (actual b) = ⊥ := by
      apply eq_bot_iff.mpr
      intro f hf
      obtain ⟨he, hz⟩ := (actual_commutes a b f).mp ((mem_Hom _ _ _).mp hf)
      have hf0 := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h)
      rw [he, hf0]
      rfl
    rw [ite_eq_right h, hb, finrank_bot]

theorem actual_cokernel_finrank (a b : ℂ) :
    Module.finrank ℂ ((Fin 4 → ℂ) ⧸ LinearMap.range (coboundary (actual a) (actual b))) =
      if a = b then 1 else 0 := by
  have hk := (coboundary (actual a) (actual b)).finrank_range_add_finrank_ker
  have hc := (LinearMap.range (coboundary (actual a) (actual b))).finrank_quotient_add_finrank
  rw [actual_hom_finrank] at hk
  omega

/-- Idempotent endomorphisms correspond to splitting the one-dimensional
spaces into their image and kernel at each vertex. The arrow squares
ensure that the image and kernel systems are both preserved. -/
def HasNontrivialIdempotent (M : Representation) : Prop :=
  ∃ f : Fin 4 → ℂ, Commutes M M f ∧ (∀ i, f i * f i = f i) ∧ f ≠ 0 ∧ f ≠ 1

theorem actual_indecomposable (a : ℂ) : ¬ HasNontrivialIdempotent (actual a) := by
  rintro ⟨f, hf, hi, h0, h1⟩
  have he := ((actual_commutes a a f).mp hf).1
  have hz : f 0 * (f 0 - 1) = 0 := by linear_combination hi 0
  rcases mul_eq_zero.mp hz with h | h
  · exact h0 (he.trans (by rw [h]; rfl))
  · exact h1 (he.trans (by rw [sub_eq_zero.mp h]; rfl))

theorem actual_increment (a b : ℂ) :
    actual (a + b) = actual a + b • (![0, 0, 0, -1] : Representation) := by
  rw [actual_eq, actual_eq]
  funext i
  fin_cases i <;> simp [neg_add_rev, add_comm]

/-- The derivative of the actual arrow parameter varies only the last arrow.
It survives quotienting by infinitesimal vertex changes. -/
theorem actual_parameter_direction_survives (a : ℂ) :
    ![0, 0, 0, (-1 : ℂ)] ∉ LinearMap.range (coboundary (actual a) (actual a)) := by
  rintro ⟨f, hf⟩
  have h₀ := congrFun hf 0
  have h₁ := congrFun hf 1
  have h₂ := congrFun hf 2
  have h₃ := congrFun hf 3
  simp [coboundary_apply, source, target, actual_eq] at h₀ h₁ h₂ h₃
  rw [← sub_eq_zero.mp h₁, ← (sub_eq_zero.mp h₀).trans (sub_eq_zero.mp h₂),
    mul_comm (f 0) a, neg_add_cancel] at h₃
  norm_num at h₃

/-- The endomorphism of the actual numerical two-vertex square requires the
same scalar at both vertices precisely when the one arrow is active. -/
def squareCommutes (a : ℂ) (f : Fin 2 → ℂ) : Prop :=
  let w := ((propagation (scaledSquare a).program).map (aeval (fun _ : Fin 1 => (1 : ℂ))))
    (Fin.last 1) (Fin.castSucc (0 : Fin 1))
  w * f 0 = f 1 * w

theorem squareCommutes_iff (a : ℂ) (f : Fin 2 → ℂ) :
    squareCommutes a f ↔ a = 0 ∨ f 0 = f 1 := by
  unfold squareCommutes
  dsimp only
  rw [scaledSquare_numerical_arrow]
  rw [show (2 * a * f 0 = f 1 * (2 * a)) ↔ 2 * a * (f 0 - f 1) = 0 by
    rw [mul_sub, sub_eq_zero, mul_comm (f 1) (2 * a)]]
  simp [mul_eq_zero, sub_eq_zero]

theorem square_idempotents (a : ℂ) (ha : a ≠ 0) (f : Fin 2 → ℂ)
    (hf : squareCommutes a f) (hi : ∀ i, f i * f i = f i) : f = 0 ∨ f = 1 := by
  have he := ((squareCommutes_iff a f).mp hf).resolve_left ha
  have hz : f 0 * (f 0 - 1) = 0 := by linear_combination hi 0
  rcases mul_eq_zero.mp hz with h | h
  · left
    funext i
    fin_cases i
    · exact h
    · exact he.symm.trans h
  · right
    have h0 := sub_eq_zero.mp h
    funext i
    fin_cases i
    · exact h0
    · exact he.symm.trans h0

theorem square_zero_splits :
    squareCommutes 0 ![1, 0] ∧ squareCommutes 0 ![0, 1] ∧
    (∀ i : Fin 2, (![1, 0] : Fin 2 → ℂ) i * ![1, 0] i = ![1, 0] i ∧
      (![0, 1] : Fin 2 → ℂ) i * ![0, 1] i = ![0, 1] i ∧
      (![1, 0] : Fin 2 → ℂ) i * ![0, 1] i = 0 ∧
      (![1, 0] : Fin 2 → ℂ) i + ![0, 1] i = 1) := by
  refine ⟨(squareCommutes_iff _ _).mpr (Or.inl rfl), (squareCommutes_iff _ _).mpr (Or.inl rfl),
    fun i => ?_⟩
  fin_cases i <;> simp

/-- The endomorphism space for the actual numerical two-vertex arrow. -/
def squareEnd (a : ℂ) : Submodule ℂ (Fin 2 → ℂ) :=
  LinearMap.ker ((2 * a) • ((LinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) - LinearMap.proj 1))

theorem mem_squareEnd (a : ℂ) (f : Fin 2 → ℂ) :
    f ∈ squareEnd a ↔ squareCommutes a f := by
  rw [squareCommutes_iff, squareEnd, LinearMap.mem_ker]
  simp [mul_eq_zero, sub_eq_zero]

theorem squareEnd_finrank (a : ℂ) :
    Module.finrank ℂ (squareEnd a) = if a = 0 then 2 else 1 := by
  by_cases ha : a = 0
  · subst a
    have h : squareEnd 0 = ⊤ := by
      ext f
      simp [mem_squareEnd, squareCommutes_iff]
    rw [h, finrank_top]
    simp
  · let E : ℂ ≃ₗ[ℂ] squareEnd a := LinearEquiv.ofBijective
      ((LinearMap.pi fun _ : Fin 2 => (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).codRestrict _
        (fun c => (mem_squareEnd _ _).mpr ((squareCommutes_iff _ _).mpr (Or.inr rfl)))) (by
        constructor
        · intro x y h
          exact congrFun (congrArg Subtype.val h) 0
        · intro f
          refine ⟨f.val 0, Subtype.ext (funext fun i => ?_)⟩
          have he := ((squareCommutes_iff _ _).mp ((mem_squareEnd _ _).mp f.property)).resolve_left ha
          fin_cases i
          · rfl
          · exact he)
    rw [ite_eq_right ha, ← E.finrank_eq, Module.finrank_self]

end Incidence.DiamondRepresentation
