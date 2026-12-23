module

public import CRT.Algebraic.Observation.SeedStack

/-!
# Marginal information and constrained capacity

Restrict a new stack to the invisible copies of the old stack. Its
rank measures the exact gain even if the two targets overlap in type.
-/

@[expose] public section
noncomputable section
namespace Incidence.Spectrum
open Representation Module

/-- Marginal rank equals the new constraints on the old kernel.
Apply to two seed stacks on the same multiplicity space. -/
theorem marginal {V A B : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (f : V →ₗ[ℂ] A) (g : V →ₗ[ℂ] B) :
    finrank ℂ (f.prod g).range =
      finrank ℂ f.range + finrank ℂ (g.comp f.ker.subtype).range := by
  let k := (g.comp f.ker.subtype).ker
  let p : k →ₗ[ℂ] (f.prod g).ker :=
    (f.ker.subtype.comp k.subtype).codRestrict _ (by
      intro x
      rw [LinearMap.ker_prod]
      exact ⟨x.val.property,x.property⟩)
  have b : Function.Bijective p := by
    constructor
    · intro x y e
      exact Subtype.ext (Subtype.ext (congrArg (fun w : (f.prod g).ker => w.val) e))
    rintro ⟨x,h⟩
    rw [LinearMap.ker_prod] at h
    exact ⟨⟨⟨x,h.1⟩,h.2⟩,rfl⟩
  have e := (LinearEquiv.ofBijective p b).finrank_eq
  have a := (g.comp f.ker.subtype).finrank_range_add_finrank_ker
  change _ + finrank ℂ k = _ at a
  have c := f.finrank_range_add_finrank_ker
  have d := (f.prod g).finrank_range_add_finrank_ker
  omega

variable {G I V S : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup S] [Module ℂ S] (π : Representation ℂ G S)
  (ρ : Representation ℂ G V) (L : I → Dual ℂ V)

/-- Covectors fixed by all indicated symmetries. -/
def fixedRows (H : Set G) : Submodule ℂ (Dual ℂ S) where
  carrier := {l | ∀ g ∈ H, ∀ s, l (π g s) = l s}
  zero_mem' := by intros g _ s; rfl
  add_mem' := by
    intro a b ha hb g m s
    simp only [LinearMap.add_apply,ha g m,hb g m]
  smul_mem' := by
    intro c a ha g m s
    simp only [LinearMap.smul_apply,ha g m]

/-- Any allowed design must supply enough fixed covectors, even for
one selected type without a full decomposition of the source. -/
theorem capacity [Fintype I] [FiniteDimensional ℂ S] [FiniteDimensional ℂ V]
    (H : I → Set G) (fix : ∀ i g, g ∈ H i → ∀ v, L i (ρ g v) = L i v)
    (inj : Function.Injective (samples ρ L)) :
    finrank ℂ (IntertwiningMap π ρ) ≤ ∑ i, finrank ℂ (fixedRows π (H i)) := by
  let p : IntertwiningMap π ρ →ₗ[ℂ] ∀ i, fixedRows π (H i) :=
    LinearMap.pi fun i => ((LinearMap.proj i).comp (stack π ρ L)).codRestrict _
      (fun f g m => stack_fixed π ρ L f i g (fix i g m))
  have j : Function.Injective p := by
    rw [injective_iff_map_eq_zero]
    intro f h
    have e : stack π ρ L f = 0 := funext fun i => congrArg Subtype.val (congrFun h i)
    ext s
    apply inj
    simpa using (invisible π ρ L f).mpr e s
  simpa only [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective j

end Incidence.Spectrum
