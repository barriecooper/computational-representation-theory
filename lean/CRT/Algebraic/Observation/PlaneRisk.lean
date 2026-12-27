module

public import CRT.Algebraic.Observation.PlaneRates
public import CRT.Algebraic.Observation.FramePrice

/-!
# One fixed Hilbert space for the marked differential
Embed all three coefficient planes into nine coordinates before buying
anything. The inherited norm counts the missing coordinate of each plane.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three.Design
open Recovery
variable {I : Type}

/-- Nine ambient coordinates of the six slice coefficients. -/
def ambient : Coeff →ₗ[ℂ] EuclideanSpace ℂ (Fin 3 × Fin 3) where
  toFun u := WithLp.toLp 2 fun p => xyz (![u.1,u.2.1,u.2.2] p.1) p.2
  map_add' u v := by
    ext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [xyz] <;> ring
  map_smul' c u := by
    ext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [xyz] <;> ring

/-- No signal directions are discarded. -/
theorem faithful : Function.Injective ambient := by
  rw [injective_iff_map_eq_zero]
  intro u h
  have z (i j : Fin 3) : xyz (![u.1,u.2.1,u.2.2] i) j = 0 :=
    congrFun (congrArg WithLp.ofLp h) (i,j)
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · fin_cases i
    · exact z 0 0
    exact z 0 1
  · fin_cases i
    · exact z 1 0
    exact z 1 1
  fin_cases i
  · exact z 2 0
  exact z 2 1

/-- A fixed source, independent of the observation kernel. -/
abbrev Signal := ↥ambient.range

/-- Coordinate identification with the complete source. -/
def encode : Coeff ≃ₗ[ℂ] Signal := LinearEquiv.ofInjective ambient faithful

/-- Squared norm is exactly the inherited cost in PlaneRates. -/
theorem encoded (u : Coeff) : ‖encode u‖^2 = cost u := by
  change ‖ambient u‖^2 = _
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  simp [ambient,cost,mass,Fin.sum_univ_succ,add_assoc]

/-- One individual reading, without any symmetry restriction. -/
def instrument (v : Plane) : Signal →ₗ[ℂ] ℂ := (probe v).comp encode.symm.toLinearMap

/-- The actual marked squared gain requirement, with repetitions. -/
def Clears [Fintype I] (v : I → Plane) (τ : ℝ) :=
  ∀ u, τ * cost u ≤ ∑ i, ‖probe (v i) u‖^2

/-- Exact bridge to arbitrary estimators with one Euclidean noise ball. -/
theorem robust [Fintype I] (v : I → Plane) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    (∃ F, Risk (Recovery.stack (X := Signal) (Y := fun _ : I => ℂ) (fun i => instrument (v i)) Finset.univ) δ ε F) ↔
      Clears v ((δ/ε)^2) := by
  rw [feasible _ hd he,Floor,encode.surjective.forall]
  simp only [encoded,energy,instrument,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,Clears]

/-- Flatten the six labelled readings of each purchased ray. -/
def rays (s : I → ℝ) (p : I × G) := act p.2 (ray (s p.1))

/-- Energy of a batch as a function of its real scale. -/
def power (s : ℝ) (u : Coeff) := 6*s^2*mass (mix s u) + 2*s^4*mass u.2.1

/-- The reduced energy is a sum over the original labelled probes. -/
theorem batches_clear [Fintype I] (s : I → ℝ) (τ : ℝ) :
    Clears (rays s) τ ↔ ∀ u, τ * cost u ≤ ∑ i, power (s i) u := by
  have eq (u : Coeff) (i : I) :
      ∑ g, ‖probe (rays s (i,g)) u‖^2 = power (s i) u := by
    simpa only [observed,rays,power] using ray_energy (s i) u
  simp only [Clears,Fintype.sum_prod_type,eq]

end Incidence.Three.Design
