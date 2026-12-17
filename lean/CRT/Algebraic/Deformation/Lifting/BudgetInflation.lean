module

public import CRT.Algebraic.Deformation.Lifting.BudgetSharing

/-! # The sharp uniform inflation factor for a sharing policy -/

@[expose] public section
noncomputable section
namespace Incidence.Budget
open LinearMap Linearized Relative Filter
open scoped Topology InnerProductSpace
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]


variable (D : X →ₗ[ℝ] Y) (S : Submodule ℝ X)

/-- Reproduce an unrestricted response using the least-norm allowed lift.
When directions are missing this operator reproduces only the projection. -/
def liftCost := ((reconstructLinear (cut D S)).comp D).toContinuousLinearMap

theorem reproduce (k : ℝ) (hk : 0 ≤ k) :
    S ⊔ ker D = ⊤ ∧ ‖liftCost D S‖ ≤ k →
      ∀ y : Y, ∀ R : ℝ, 0 < R → value (cut D S) y (k * R) ≤ value D y R := by
  rintro ⟨all,bound⟩ y R hr
  let x := fit D y R
  have r : D x ∈ range (cut D S) := by
    unfold cut
    rw [range_comp,Submodule.range_subtype,lost,all]
    trivial
  have b : ‖reconstruct (cut D S) (D x)‖ ≤ k * R :=
    ((liftCost D S).le_opNorm x).trans
      (mul_le_mul bound (feasible D y R hr.le) (norm_nonneg _) hk)
  have e := (reconstruct_image _ _).trans (Submodule.starProjection_eq_self_iff.mpr r)
  exact (least (cut D S) y _ (reconstruct (cut D S) (D x)).val b).trans_eq (by rw [e]; rfl)

theorem inflation_on_range (k : ℝ) (hk : 0 ≤ k) :
    (∀ x : X, ∀ R : ℝ, 0 < R → value (cut D S) (D x) (k * R) ≤ value D (D x) R) ↔
      S ⊔ ker D = ⊤ ∧ ‖liftCost D S‖ ≤ k := by
  constructor
  · intro h
    have e (x : X) : value (cut D S) (D x) (k * ‖x‖) = 0 := by
      by_cases hx : x = 0
      · simp [hx,zero]
      have a := h x ‖x‖ (norm_pos_iff.mpr hx)
      rw [(vanishes _ _ _ (norm_nonneg _)).mpr ⟨x,le_rfl,rfl⟩] at a
      exact le_antisymm a (norm_nonneg _)
    have r (x : X) : D x ∈ range (cut D S) := by
      obtain ⟨u,_,hu⟩ := (vanishes _ _ _ (mul_nonneg hk (norm_nonneg x))).mp (e x)
      exact ⟨u,hu⟩
    constructor
    · rw [Submodule.eq_top_iff']
      intro x
      apply (lost _ _ _).mp
      have a := r x
      unfold cut at a
      rwa [range_comp,Submodule.range_subtype] at a
    apply ContinuousLinearMap.opNorm_le_bound _ hk
    intro x
    exact (threshold _ _ _ (r x) (mul_nonneg hk (norm_nonneg _))).mp (e x)
  intro h u R hr
  exact reproduce D S k hk h (D u) R hr

theorem inflation (k : ℝ) (hk : 0 ≤ k) :
    (∀ y : Y, ∀ R : ℝ, 0 < R → value (cut D S) y (k * R) ≤ value D y R) ↔
      S ⊔ ker D = ⊤ ∧ ‖liftCost D S‖ ≤ k := by
  constructor
  · exact fun h => (inflation_on_range D S k hk).mp fun x => h (D x)
  exact reproduce D S k hk

variable [FiniteDimensional ℝ Y] (A B : X →ₗ[ℝ] Y)

theorem curve_inflation (base : S.map A = range A) (k : ℝ) (hk : 0 ≤ k) :
    (∀ y : Y, ∀ R : ℝ, 0 < R →
      curve (cut A S) (cut B S) y (k * R) ≤ curve A B y R) ↔
      ties A S ⊔ ker (velocity A B) = ⊤ ∧ ‖liftCost (velocity A B) (ties A S)‖ ≤ k := by
  constructor
  · intro h
    apply (inflation_on_range _ _ k hk).mp
    intro x R hr
    have e := h (velocity A B x) R hr
    rw [restrict_curve S A B base _ (mul_nonneg hk hr.le),curve] at e
    have p : (range A)ᗮ.starProjection (velocity A B x) = velocity A B x :=
      Submodule.starProjection_eq_self_iff.mpr
        ((range A)ᗮ.starProjection_apply_mem (B x.val))
    rw [p] at e
    exact e
  intro h y R hr
  rw [restrict_curve S A B base y (mul_nonneg hk hr.le)]
  exact (inflation _ _ k hk).mpr h _ R hr

end Incidence.Budget
