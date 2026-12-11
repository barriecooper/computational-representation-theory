module

public import CRT.Algebraic.Deformation.Lifting.QuantitativeOverlap

@[expose] public section

namespace Incidence.Linearized.OverlapComplex

variable {R X Y Z U V W A B C : Type*} [CommRing R]
  [AddCommGroup X] [Module R X] [NormedAddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
  [AddCommGroup U] [Module R U] [NormedAddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup A] [Module R A] [NormedAddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
variable {S : OverlapComplex R X Y Z} {T : OverlapComplex R U V W}
  {J : OverlapComplex R A B C}

/-- Cost reflects a declared filtration on the degree-zero corrections.
The edge bound is an independent assumption even for an exact chain map. -/
structure Control (f : Hom S T) (F : ℕ → Submodule R X) (G : ℕ → Submodule R U)
    (budget : ℕ → ℕ) (gain : ℝ) : Prop where
  nonneg : 0 ≤ gain
  support : ∀ k, (F k).map f.f₀ ≤ G (budget k)
  bound : ∀ y, ‖f.f₁ y‖ ≤ gain * ‖y‖

theorem Control.identity (S : OverlapComplex R X Y Z) (F : ℕ → Submodule R X) :
    Control (Hom.id S) F F id 1 := by
  refine ⟨zero_le_one, fun k => ?_, fun y => ?_⟩
  · change (F k).map LinearMap.id ≤ F k
    rw [Submodule.map_id]
  · change ‖y‖ ≤ 1 * ‖y‖
    rw [one_mul]

theorem Control.comp {f : Hom S T} {g : Hom T J}
    {F : ℕ → Submodule R X} {G : ℕ → Submodule R U} {H : ℕ → Submodule R A}
    {b c : ℕ → ℕ} {L M : ℝ} (hf : Control f F G b L) (hg : Control g G H c M) :
    Control (g.comp f) F H (c ∘ b) (M * L) := by
  refine ⟨mul_nonneg hg.nonneg hf.nonneg, fun k => ?_, fun y => ?_⟩
  · change (F k).map (g.f₀.comp f.f₀) ≤ H (c (b k))
    rintro _ ⟨x, hx, rfl⟩
    exact hg.support _ ⟨f.f₀ x, hf.support _ ⟨x, hx, rfl⟩, rfl⟩
  · change ‖g.f₁ (f.f₁ y)‖ ≤ _
    exact (hg.bound _).trans ((mul_le_mul_of_nonneg_left (hf.bound _) hg.nonneg).trans_eq (by ring))

theorem Control.residual {f : Hom S T} {F : ℕ → Submodule R X} {G : ℕ → Submodule R U}
    {b : ℕ → ℕ} {L : ℝ} (h : Control f F G b L) {k : ℕ} {z : S.Z1} {ε : ℝ}
    (hz : S.ResidualWithin (F k) z ε) :
    T.ResidualWithin (G (b k)) (f.cocycles z) (L * ε) :=
  f.residual_transport S T _ _ (h.support k) L h.nonneg h.bound z hz

/-- Without exact commutation only the residual at a chosen candidate
is compared. The additive defect is charged explicitly. -/
theorem residual_with_defect (f₀ : X →ₗ[R] U) (f₁ : Y →ₗ[R] V)
    (x : X) (z : Y) {L ε δ : ℝ} (hL : 0 ≤ L)
    (bound : ∀ y, ‖f₁ y‖ ≤ L * ‖y‖)
    (he : ‖z - S.d₀ x‖ ≤ ε) (square : ‖f₁ (S.d₀ x) - T.d₀ (f₀ x)‖ ≤ δ) :
    ‖f₁ z - T.d₀ (f₀ x)‖ ≤ L * ε + δ := by
  have h : f₁ z - T.d₀ (f₀ x) = f₁ (z - S.d₀ x) + (f₁ (S.d₀ x) - T.d₀ (f₀ x)) := by
    rw [map_sub]
    abel
  rw [h]
  exact (norm_add_le _ _).trans
    (add_le_add ((bound _).trans (mul_le_mul_of_nonneg_left he hL)) square)

end Incidence.Linearized.OverlapComplex
