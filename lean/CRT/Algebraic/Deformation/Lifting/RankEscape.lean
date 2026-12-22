module

public import CRT.Algebraic.Deformation.Lifting.MovingBoundary
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # First variation forces rank gain on a punctured neighbourhood -/

@[expose] public section
noncomputable section
namespace Incidence.Relative
open LinearMap
open scoped InnerProductSpace
variable {K X Y : Type} [RCLike K] [NormedAddCommGroup X] [InnerProductSpace K X]
  [FiniteDimensional K X] [NormedAddCommGroup Y] [InnerProductSpace K Y]
  [FiniteDimensional K Y] (d : X →ₗ[K] Y) (S : Submodule K X)

open Filter Module
open scoped Topology

/-- Persistence of a whole finite space of limiting vectors. No continuous
choice of a basis of the moving spaces is assumed. -/
theorem persistence {ι : Type} {l : Filter ι} (V : Submodule K Y)
    (U : ι → Submodule K Y)
    (h : ∀ v : V, ∃ y : ι → Y, Tendsto y l (𝓝 v.val) ∧ ∀ i, y i ∈ U i) :
    ∀ᶠ i in l, finrank K V ≤ finrank K (U i) := by
  choose f hf mf using h
  let b := finBasis K V
  have lin := b.linearIndependent.map' V.subtype (ker_eq_bot.mpr V.subtype_injective)
  have t : Tendsto (fun i j => f (b j) i) l (𝓝 (V.subtype ∘ b)) :=
    tendsto_pi_nhds.mpr fun j => hf (b j)
  filter_upwards [t.eventually lin.eventually] with i hi
  let v := fun j => (⟨f (b j) i,mf _ i⟩ : U i)
  have a : LinearIndependent K v := LinearIndependent.of_comp (U i).subtype hi
  simpa using a.fintype_card_le_finrank

/-- The normal derivative on the old kernel in harmonic coordinates. -/
def velocity (A B : X →ₗ[K] Y) : ker A →ₗ[K] Y :=
  (range A)ᗮ.starProjection.toLinearMap.comp (B.comp (ker A).subtype)

/-- The rank of the normal derivative lower-bounds the punctured rank increase. -/
theorem variation (A : K → X →ₗ[K] Y) (B : X →ₗ[K] Y)
    (der : ∀ x, HasDerivAt (fun t => A t x) (B x) 0) :
    ∀ᶠ t in 𝓝[≠] (0 : K), finrank K (range (A 0)) +
      finrank K (range (velocity (A 0) B)) ≤ finrank K (range (A t)) := by
  let U := range (A 0)
  let V := range (velocity (A 0) B)
  have dis : U ⊓ V = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    rintro y ⟨h,u,rfl⟩
    exact (inner_self_eq_zero (𝕜 := K)).mp
      ((U.mem_orthogonal _).mp (Uᗮ.starProjection_apply_mem (B u)) _ h)
  have dim := U.finrank_sup_add_finrank_inf_eq V
  rw [dis,finrank_bot,add_zero] at dim
  rw [← dim]
  apply persistence (U ⊔ V) (fun t => range (A t))
  intro v
  obtain ⟨_,⟨x,rfl⟩,_,⟨u,rfl⟩,e⟩ := Submodule.mem_sup.mp v.property
  obtain ⟨z,hz⟩ := U.starProjection_apply_mem (B u)
  let q := slope (fun t => A t u) 0
  refine ⟨fun t => A t x + (q t - A t z),?_,fun t => ?_⟩
  · have a := ((der x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add
      ((der u).tendsto_slope.sub ((der z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
    have eq : A 0 x + (B u - A 0 z) = v.val := by
      rw [hz,← Submodule.starProjection_orthogonal_val]
      exact e
    rw [← eq]
    exact a
  · refine (range (A t)).add_mem (mem_range_self _ _) ((range (A t)).sub_mem ?_ (mem_range_self _ _))
    unfold q
    rw [slope_def_module,mem_ker.mp u.property,sub_zero,sub_zero]
    exact (range (A t)).smul_mem _ (mem_range_self _ _)

end Incidence.Relative
