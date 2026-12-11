module

public import CRT.Algebraic.Deformation.Lifting.OverlapMaps
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

namespace Incidence.Linearized.OverlapComplex

open scoped ENat

variable {R X Y Z X' Y' Z' : Type*} [CommRing R]
  [AddCommGroup X] [Module R X] [NormedAddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z] [AddCommGroup X'] [Module R X']
  [NormedAddCommGroup Y'] [Module R Y'] [AddCommGroup Z'] [Module R Z']
variable (S : OverlapComplex R X Y Z) (T : OverlapComplex R X' Y' Z')

/-- Tolerance is measured in the edge norm of the actual marked cocycle
after subtraction of an allowed boundary. -/
def ResidualWithin (F : Submodule R X) (z : S.Z1) (ε : ℝ) : Prop :=
  ∃ x ∈ F, ‖z.val - S.d₀ x‖ ≤ ε

theorem residual_mono {F G : Submodule R X} {z : S.Z1} {ε δ : ℝ} (hFG : F ≤ G) (hed : ε ≤ δ) :
    S.ResidualWithin F z ε → S.ResidualWithin G z δ := by
  rintro ⟨x, hx, h⟩
  exact ⟨x, hFG hx, h.trans hed⟩

theorem residual_zero (F : Submodule R X) (z : S.Z1) :
    S.ResidualWithin F z 0 ↔ z ∈ F.map S.boundary := by
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp h)).symm⟩
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    have hz := congrArg Subtype.val h
    change S.d₀ x = z.val at hz
    rw [hz, sub_self, norm_zero]

theorem unrestricted_zero (z : S.Z1) :
    S.ResidualWithin ⊤ z 0 ↔ (LinearMap.range S.boundary).mkQ z = 0 := by
  rw [residual_zero, Submodule.map_top]
  exact (Submodule.Quotient.mk_eq_zero _).symm

/-- Residuals for a changed mark are transported by shifting the
candidate correction by the same boundary. -/
theorem mark_residual (F : Submodule R X) (z : S.Z1) (x : X) (hx : x ∈ F) (ε : ℝ) :
    S.ResidualWithin F (z + S.boundary x) ε ↔ S.ResidualWithin F z ε := by
  constructor
  · rintro ⟨c, hc, he⟩
    refine ⟨c - x, F.sub_mem hc hx, ?_⟩
    rw [map_sub]
    have h : z.val - (S.d₀ c - S.d₀ x) = (z + S.boundary x).val - S.d₀ c := by
      change _ = z.val + S.d₀ x - S.d₀ c
      abel
    rwa [h]
  · rintro ⟨c, hc, he⟩
    refine ⟨c + x, F.add_mem hc hx, ?_⟩
    change ‖z.val + S.d₀ x - S.d₀ (c + x)‖ ≤ ε
    rw [map_add, add_sub_add_right_eq_sub]
    exact he

noncomputable def residualBudget (F : ℕ → Submodule R X) (z : S.Z1) (ε : ℝ) : ℕ∞ := by
  classical
  exact if h : ∃ k, S.ResidualWithin (F k) z ε then ↑(Nat.find h) else ⊤

theorem residualBudget_le (F : ℕ → Submodule R X) (hF : Monotone F) (z : S.Z1) (ε : ℝ)
    (k : ℕ) : S.residualBudget F z ε ≤ (k : ℕ∞) ↔ S.ResidualWithin (F k) z ε := by
  classical
  unfold residualBudget
  split
  · rename_i h
    exact ⟨fun he => S.residual_mono (hF (ENat.natCast_le_natCast.mp he)) le_rfl (Nat.find_spec h),
      fun he => ENat.natCast_le_natCast.mpr (Nat.find_min' h he)⟩
  · rename_i h
    exact ⟨fun he => (ENat.natCast_ne_top k (top_le_iff.mp he)).elim, fun he => (h ⟨k, he⟩).elim⟩

theorem residualBudget_attains (F : ℕ → Submodule R X) (hF : Monotone F) (z : S.Z1)
    (ε : ℝ) (k : ℕ) (h : S.residualBudget F z ε = (k : ℕ∞)) :
    S.ResidualWithin (F k) z ε ∧ ∀ l < k, ¬ S.ResidualWithin (F l) z ε := by
  refine ⟨(S.residualBudget_le F hF z ε k).mp h.le, fun l hl he => ?_⟩
  have hh := (S.residualBudget_le F hF z ε l).mpr he
  rw [h] at hh
  exact (not_le_of_gt hl) (ENat.natCast_le_natCast.mp hh)

theorem residualBudget_top (F : ℕ → Submodule R X) (z : S.Z1) (ε : ℝ) :
    S.residualBudget F z ε = ⊤ ↔ ¬ ∃ k, S.ResidualWithin (F k) z ε := by
  classical
  unfold residualBudget
  split
  · rename_i h
    simp [ENat.natCast_ne_top, h]
  · simp_all

/-- Composition multiplies the supplied bounds on edge errors. -/
theorem Hom.comp_bound {S : OverlapComplex R X Y Z} {T : OverlapComplex R X' Y' Z'}
    (f : Hom S T) (g : Hom T S) {L M : ℝ} (hM : 0 ≤ M)
    (hL : ∀ e, ‖f.f₁ e‖ ≤ L * ‖e‖) (hg : ∀ e, ‖g.f₁ e‖ ≤ M * ‖e‖) (e : Y) :
    ‖(g.comp f).f₁ e‖ ≤ (M * L) * ‖e‖ := by
  change ‖g.f₁ (f.f₁ e)‖ ≤ _
  exact (hg _).trans ((mul_le_mul_of_nonneg_left (hL _) hM).trans_eq (by ring))

/-- The filtration majorant must be verified on actual allowed
correction data. Commutation alone supplies no cost inequality. -/
theorem Hom.residual_transport (f : Hom S T) (F : Submodule R X) (G : Submodule R X')
    (hFG : F.map f.f₀ ≤ G) (L : ℝ) (hL : 0 ≤ L)
    (bound : ∀ e, ‖f.f₁ e‖ ≤ L * ‖e‖) (z : S.Z1) {ε : ℝ}
    (h : S.ResidualWithin F z ε) : T.ResidualWithin G (f.cocycles z) (L * ε) := by
  obtain ⟨x, hx, he⟩ := h
  refine ⟨f.f₀ x, hFG ⟨x, hx, rfl⟩, ?_⟩
  change ‖f.f₁ z.val - T.d₀ (f.f₀ x)‖ ≤ _
  have hw := LinearMap.congr_fun f.map₀ x
  change T.d₀ (f.f₀ x) = f.f₁ (S.d₀ x) at hw
  rw [hw, ← map_sub]
  exact (bound _).trans (mul_le_mul_of_nonneg_left he hL)

end Incidence.Linearized.OverlapComplex
