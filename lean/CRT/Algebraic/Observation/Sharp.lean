module

public import CRT.Algebraic.Observation.CharacterBound

/-!
# Realising unrestricted multiplicity maps

`extend` realises every family of blocks. `sharp` attains the character
bound among intertwiners. No closure of a permitted probe list under
this construction is assumed.
-/

@[expose] public section
noncomputable section
namespace Incidence.Spectrum
open Representation Module
variable {G ι V W : Type} [Group G] [Fintype G] [Fintype ι]
  {U : ι → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
  [∀ i, FiniteDimensional ℂ (U i)]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (σ : ∀ i, Representation ℂ G (U i)) [∀ i, IsIrreducible (σ i)]
  (ρ : Representation ℂ G V) (τ : Representation ℂ G W)
variable (h : Separated σ) (a : Full σ ρ)
  (L : ∀ i, Copies σ ρ i →ₗ[ℂ] Copies σ τ i)

/-- Recombine any chosen multiplicity maps in the original spaces. -/
def lift (h : Separated σ) (a : Full σ ρ) : V →ₗ[ℂ] W :=
  (assemble σ τ).comp ((repeatMap σ ρ τ L).comp (chart σ ρ h a).symm.toLinearMap)

include h a in
omit [FiniteDimensional ℂ W] in
/-- On a single simple image the construction applies exactly the given block. -/
theorem lift_apply (i : ι) (f : Copies σ ρ i) (v : U i) :
    lift σ ρ τ L h a (f v) = (L i f) v := by
  classical
  let c := (finBasis ℂ (U i)).repr v
  let x : Columns σ ρ := Pi.single i (fun j => c j • f)
  have u : assemble σ ρ x = f v := by
    change (∑ k, ∑ j, x k j (finBasis ℂ (U k) j)) = _
    rw [Fintype.sum_eq_single i]
    · simp only [x,Pi.single_eq_same,IntertwiningMap.smul_apply]
      conv => rhs; rw [← (finBasis ℂ (U i)).sum_repr v,map_sum]
      simp [c]
    · intro k b; simp [x,Pi.single_eq_of_ne b]
  change assemble σ τ (repeatMap σ ρ τ L ((chart σ ρ h a).symm (f v))) = _
  rw [show (chart σ ρ h a).symm (f v) = x from
    (chart σ ρ h a).symm_apply_eq.mpr u.symm]
  change (∑ k, ∑ j, L k (x k j) (finBasis ℂ (U k) j)) = _
  rw [Fintype.sum_eq_single i]
  · simp only [x,Pi.single_eq_same,map_smul,IntertwiningMap.smul_apply]
    conv => rhs; rw [← (finBasis ℂ (U i)).sum_repr v,map_sum]
    simp [c]
  · intro k b; simp [x,Pi.single_eq_of_ne b]

/-- The recombined linear map respects the group action. -/
def extend (h : Separated σ) (a : Full σ ρ) : IntertwiningMap ρ τ where
  toLinearMap := lift σ ρ τ L h a
  isIntertwining' g := by
    ext v
    obtain ⟨x,rfl⟩ := (chart σ ρ h a).surjective v
    change lift σ ρ τ L h a (ρ g (∑ i, ∑ j, x i j (finBasis ℂ (U i) j))) =
      τ g (lift σ ρ τ L h a (∑ i, ∑ j, x i j (finBasis ℂ (U i) j)))
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← (x i j).isIntertwining, lift_apply,lift_apply,IntertwiningMap.isIntertwining]

include h a in
omit [FiniteDimensional ℂ W] in
/-- Recover the prescribed maps by postcomposition. -/
theorem prescribed : block σ ρ τ (extend σ ρ τ L h a) = L := by
  funext i
  apply LinearMap.ext
  intro f
  exact DFunLike.ext _ _ (lift_apply σ ρ τ h a L i f)

private theorem optimal (X Y : Type) [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y] :
    ∃ f : X →ₗ[ℂ] Y, finrank ℂ f.ker = finrank ℂ X - finrank ℂ Y := by
  rcases le_total (finrank ℂ X) (finrank ℂ Y) with u | u
  · obtain ⟨f,e⟩ := finrank_le_iff_exists_linearMap.mp u
    exact ⟨f,by rw [LinearMap.ker_eq_bot.mpr e,finrank_bot,Nat.sub_eq_zero_of_le u]⟩
  · obtain ⟨f,e⟩ := finrank_le_iff_exists_linearMap.mp u
    have s : Function.Surjective f.leftInverse := fun y =>
      ⟨f y,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr e) y⟩
    have t := f.leftInverse.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr s,finrank_top] at t
    exact ⟨f.leftInverse,by omega⟩

include h a in
/-- Sharp character bound for unrestricted equivariant linear observations. -/
theorem sharp : ∃ T : IntertwiningMap ρ τ,
    finrank ℂ T.toLinearMap.ker = deficit σ ρ τ := by
  choose F u using fun i => optimal (Copies σ ρ i) (Copies σ τ i)
  refine ⟨extend σ ρ τ F h a,?_⟩
  rw [exact_nullity σ ρ τ _ h a,prescribed]
  simp only [u,deficit]

end Incidence.Spectrum
