module

public import CRT.Algebraic.Observation.BallRecovery
public import CRT.Algebraic.Observation.SharpRecovery

/-!
# Linear separation of a velocity from a nuisance space

The quotient test needs no metric. A single symmetry with different
eigenvalues can certify it, even before choosing a decoder.
-/

@[expose] public section
noncomputable section
namespace Incidence.Jet
open LinearMap
variable {W Y U : Type} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]

/-- Recover all velocities while annihilating the entire nuisance span. -/
theorem separate (L : W →ₗ[ℂ] Y) (N : Submodule ℂ Y) :
    (∃ D : Y →ₗ[ℂ] W, (∀ v, D (L v) = v) ∧ ∀ y ∈ N, D y = 0) ↔
      Function.Injective (N.mkQ.comp L) := by
  constructor
  · rintro ⟨D,h,g⟩ v w e
    have m : L v - L w ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change N.mkQ (L v - L w) = 0
      rw [map_sub,sub_eq_zero]
      exact e
    simpa [map_sub,h,sub_eq_zero] using g _ m
  · intro inj
    obtain ⟨R,h⟩ := exists_leftInverse_of_injective _ (ker_eq_bot.mpr inj)
    refine ⟨R.comp N.mkQ,fun v => LinearMap.congr_fun h v,?_⟩
    intro y hy
    have e : N.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero N).mpr hy
    simp [e]

/-- An intertwining velocity and nuisance map with distinct scalar actions
separate after observation. It suffices to check one group element. -/
theorem characters (L : W →ₗ[ℂ] Y) (Q : U →ₗ[ℂ] Y) (T : Y →ₗ[ℂ] Y)
    (a b : ℂ) (hne : a ≠ b) (inj : Function.Injective L)
    (lin : ∀ v, T (L v) = L (a • v)) (quad : ∀ u, T (Q u) = Q (b • u)) :
    Function.Injective ((range Q).mkQ.comp L) := by
  intro v w e
  have m : L (v-w) ∈ range Q := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change (range Q).mkQ (L (v-w)) = 0
    rw [map_sub,map_sub,sub_eq_zero]
    exact e
  obtain ⟨u,hu⟩ := m
  have h := quad u
  rw [hu,lin,map_smul,map_smul,hu] at h
  have z : (a-b) • L (v-w) = 0 := by rw [sub_smul,h,sub_self]
  exact sub_eq_zero.mp (inj (by rw [(smul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr hne),map_zero]))

/-- An equivariant bilinear term transforms with the product character. -/
theorem product (Q : W →ₗ[ℂ] W →ₗ[ℂ] Y) (T : Y →ₗ[ℂ] Y) (a : ℂ)
    (eqv : ∀ v w, T (Q v w) = Q (a • v) (a • w)) (v w : W) :
    T (Q v w) = a^2 • Q v w := by
  simp [eqv,map_smul,smul_smul,pow_two]

/-- Changing the second path coefficient changes only a tangent vector. -/
theorem normal (L : W →ₗ[ℂ] Y) (q : Y) (a : W) :
    (range L).mkQ (q + L a) = (range L).mkQ q := by
  have e : (range L).mkQ (L a) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨a,rfl⟩
  rw [map_add,e,add_zero]

end Incidence.Jet

namespace Incidence.Jet
open Recovery
variable {X Z : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]

/-- Project away an arbitrary additive nuisance. The norm condition is
met by orthogonal projection onto its complement. The lower bound here
requires every vector in N to be available at each parameter. -/
theorem projected [FiniteDimensional ℂ X] [Nontrivial X]
    (L : X →ₗ[ℂ] Z) (N : Submodule ℂ Z) (P : Z →ₗ[ℂ] Z)
    (zero : ∀ z ∈ N, P z = 0) (diff : ∀ z, P z - z ∈ N)
    (contract : ∀ z, ‖P z‖ ≤ ‖z‖) (hi : Function.Injective (N.mkQ.comp L))
    {δ : ℝ} (hd : 0 ≤ δ) :
    ∃ σ, Least (P.comp L) σ ∧
      IsLeast {r | ∃ F : Z → X, ∀ x y n, n ∈ N →
        ‖y - (L x + n)‖ ≤ δ → ‖F y - x‖ ≤ r} (δ/σ) := by
  have inj : Function.Injective (P.comp L) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply (injective_iff_map_eq_zero _).mp hi
    change N.mkQ (L x) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change P (L x) = 0 at hx
    simpa [hx] using N.neg_mem (diff (L x))
  obtain ⟨σ,h⟩ := exists_least _ inj
  refine ⟨σ,h,⟨fun y => estimate _ h.injective (P y),?_⟩,?_⟩
  · intro x y n hn e
    apply upper h δ
    simpa [map_sub,map_add,zero n hn] using (contract _).trans e
  · rintro r ⟨F,hF⟩
    apply lower h hd (F := F)
    intro x y e
    apply hF x y _ (diff (L x))
    rwa [add_comm,sub_add_cancel]

end Incidence.Jet
