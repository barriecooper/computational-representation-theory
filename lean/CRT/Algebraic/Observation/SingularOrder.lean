module

public import CRT.Algebraic.Deformation.Lifting.OrderedEnergy
public import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
# Reading small levels without supplied frames

Mathlib lists singular values from the large end. Reverse at the
source dimension, retaining all null directions, before using the real
variational comparison. No frame continuity or spectral gaps are needed.
-/

@[expose] public section
noncomputable section
namespace Incidence.Budget
open LinearMap Module Filter Relative
open scoped Topology
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {n m : ℕ}

/-- Squared gain counted from the bottom, with a zero-based source index. -/
def level (D : X →ₗ[ℝ] Y) (i : Fin (finrank ℝ X)) := D.singularValues i.rev.val ^ 2

/-- Repeated and zero levels are retained even for rectangular maps. -/
theorem level_minmax (D : X →ₗ[ℝ] Y) (i : Fin (finrank ℝ X))
    (Z : Type) [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (dim : finrank ℝ Z = i.val + 1) : minmax Z D ^ 2 = level D i := by
  let h := D.isSymmetric_adjoint_comp_self
  let e := (h.eigenvectorBasis rfl).reindex Fin.revPerm
  let a (j : Fin (finrank ℝ X)) := h.eigenvalues rfl j.rev
  have mono : Monotone a := fun _ _ le => h.eigenvalues_antitone rfl (Fin.rev_le_rev.mpr le)
  have eig (j) : D.adjoint (D (e j)) = a j • e j := by
    simpa only [e,a,OrthonormalBasis.reindex_apply,Fin.revPerm_symm,Fin.revPerm_apply,
      LinearMap.comp_apply,RCLike.ofReal_real_eq_id,id_eq] using h.apply_eigenvectorBasis rfl j.rev
  rw [ordered_energy D e a mono eig i Z dim,level,D.sq_singularValues_fin rfl]

/-- The zero threshold measures source nullity, independently of output size. -/
theorem level_zero (D : X →ₗ[ℝ] Y) (i : Fin (finrank ℝ X)) :
    level D i = 0 ↔ i.val < finrank ℝ D.ker := by
  rw [level,sq_eq_zero_iff,D.singularValues_eq_zero_iff_le_finrank_range,Fin.val_rev]
  have := D.finrank_range_add_finrank_ker
  omega

-- Rectangular regression. A scalar output leaves the first two levels zero.
example (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (h : i.val < 2) : level D i = 0 := by
  rw [level_zero]
  have a := D.finrank_range_add_finrank_ker
  have b := D.range.finrank_le
  simp at a b
  omega

example (i : Fin (finrank ℝ X)) : level (0 : X →ₗ[ℝ] Y) i = 0 := by
  simp [level]

variable (A B C : X →ₗ[ℝ] Y) (L : ℝ → X →L[ℝ] Y)

/-- First variation of every small squared gain. The trial dimension
is shared across source and kernel and can include repeated levels. -/
theorem first_level (hL : Tendsto L (𝓝[≠] 0) (𝓝 B.toContinuousLinearMap))
    (i : Fin (finrank ℝ X)) (j : Fin (finrank ℝ (ker A))) (ij : i.val = j.val)
    {Z : Type} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (f : Z →ₗ[ℝ] ker A) (hf : Function.Injective f) (dim : finrank ℝ Z = j.val+1) :
    Tendsto (fun t => level (path A L t) i / t^2) (𝓝[≠] 0)
      (𝓝 (level (velocity A B) j)) := by
  have lim := (first_minmax Z A B L hL f hf).pow 2
  simp only [div_pow,sq_abs,level_minmax _ i Z (ij.symm ▸ dim),level_minmax _ j Z dim] at lim
  exact lim

/-- The fourth-power energy law needs the tangency hypothesis. -/
theorem second_level (h : ker A ≤ (range A).comap B)
    (hL : Tendsto L (𝓝[≠] 0) (𝓝 C.toContinuousLinearMap))
    (i : Fin (finrank ℝ X)) (j : Fin (finrank ℝ (ker A))) (ij : i.val = j.val)
    {Z : Type} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (f : Z →ₗ[ℝ] ker A) (hf : Function.Injective f) (dim : finrank ℝ Z = j.val+1) :
    Tendsto (fun t => level (jet A B L t) i / t^4) (𝓝[≠] 0)
      (𝓝 (level (velocity A (corrected A B C)) j)) := by
  have lim := second_energy Z A B C L h hL f hf
  simp only [level_minmax _ i Z (ij.symm ▸ dim),level_minmax _ j Z dim] at lim
  exact lim

end Incidence.Budget
