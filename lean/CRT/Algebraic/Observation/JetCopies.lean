module

public import CRT.Algebraic.Observation.JetSeparation
public import CRT.Algebraic.Observation.CharacterBound

/-!
# Which copies of the velocity survive?

Compose the actual linear channel with an equivariant map killing exactly
the nuisance. The kernel count only needs a complete source character list.
-/

@[expose] public section
noncomputable section
namespace Incidence.Jet
open Representation Module Spectrum
variable {G ι V W Z : Type} [Group G] [Fintype ι]
  {U : ι → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
  [∀ i, FiniteDimensional ℂ (U i)]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z]
  (σ : ∀ i, Representation ℂ G (U i)) [∀ i, IsIrreducible (σ i)]
  {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
  {π : Representation ℂ G Z}

/-- Copy-space decision for an observer followed by a nuisance quotient
or projection. The kernel is taken after composing the two intertwiners. -/
theorem copies [Fintype G] (L : IntertwiningMap ρ τ) (P : IntertwiningMap τ π)
    (sep : Separated σ) (full : Full σ ρ) :
    (∃ D : W →ₗ[ℂ] V, (∀ v, D (L v) = v) ∧ ∀ y ∈ P.toLinearMap.ker, D y = 0) ↔
      ∑ i, finrank ℂ (U i) * finrank ℂ (block σ ρ π (P.comp L) i).ker = 0 := by
  refine (separate L.toLinearMap P.toLinearMap.ker).trans ?_
  rw [← exact_nullity σ ρ π (P.comp L) sep full,
    Submodule.finrank_eq_zero,LinearMap.ker_eq_bot]
  rw [injective_iff_map_eq_zero,injective_iff_map_eq_zero]
  simp only [LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
    LinearMap.mem_ker]
  rfl

omit [FiniteDimensional ℂ V] in
/-- Exact quadratic substitution with second coefficient a. The
acceleration term is linear and the cubic and quartic are displayed. -/
theorem expand (L : V →ₗ[ℂ] W) (Q : V →ₗ[ℂ] V →ₗ[ℂ] W)
    (v a : V) (t : ℂ) :
    let z := t • v + t^2 • a
    L z + Q z z = t • L v + t^2 • (L a + Q v v) +
      t^3 • (Q v a + Q a v) + t^4 • Q a a := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_add,smul_smul]
  rw [show t*t = t^2 by ring,show t*t^2 = t^3 by ring,show t^2*t = t^3 by ring,
    show t^2*t^2 = t^4 by ring]
  abel

end Incidence.Jet
