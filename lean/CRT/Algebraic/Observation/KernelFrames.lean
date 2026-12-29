module

public import CRT.Algebraic.Observation.PairedObstruction
public import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
# Two orthonormal frames from one completion kernel

On active diagonal data both coordinate projections are injective.
Diagonalize the graph map between their images, not either pure block.
`graphFrames` supplies the paired length identity to the metric estimates.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure
open Module Matrix LinearMap
open scoped InnerProductSpace

/-- Euclidean active port. Polarization itself still uses ordinary transpose. -/
abbrev Port (n : ℕ) := EuclideanSpace ℂ (Fin n)

variable {n k : ℕ} {A D : Sq n} {s : Fin n → ℝ}

private theorem pairedBasis {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (F : W →ₗ[ℂ] Port n) (hf : Function.Injective F) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℂ W)) ℂ W)
      (y : Fin (finrank ℂ W) → Port n), Orthonormal ℂ y ∧
      ∀ i, ∃ t : ℝ, 0 < t ∧ F (b i) = (t : ℂ) • y i := by
  let h := F.isSymmetric_adjoint_comp_self
  let b := h.eigenvectorBasis rfl
  let u i := F (b i)
  have nz (i) : u i ≠ 0 := fun e => b.orthonormal.ne_zero i (hf (e.trans (map_zero F).symm))
  let y i := (‖u i‖ : ℂ)⁻¹ • u i
  refine ⟨b,y,⟨?_,?_⟩,fun i => ⟨‖u i‖,norm_pos_iff.mpr (nz i),?_⟩⟩
  · intro i
    simp [y,norm_smul,nz i]
  · intro i j hij
    have e : F.adjoint (F (b j)) = (h.eigenvalues rfl j : ℂ) • b j :=
      h.apply_eigenvectorBasis rfl j
    simp only [y,u,inner_smul_left,inner_smul_right,← adjoint_inner_right F,e,
      b.orthonormal.2 hij,mul_zero]
  · exact (smul_inv_smul₀ (by exact_mod_cast (norm_pos_iff.mpr (nz i)).ne' :
      (‖u i‖ : ℂ) ≠ 0) (u i)).symm

/-- Metric action of a square matrix on the active Euclidean coordinates. -/
def portMap (A : Sq n) : Port n →ₗ[ℂ] Port n :=
  let e := WithLp.linearEquiv 2 ℂ (Fin n → ℂ)
  e.symm.toLinearMap.comp (A.mulVecLin.comp e.toLinearMap)

private theorem activeInj (p : ∀ i, 0 < s i) : Function.Injective (portMap (spectrum s)) := by
  intro x y h
  apply (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).injective
  funext i
  have e : (spectrum s *ᵥ x.ofLp) i = (spectrum s *ᵥ y.ofLp) i :=
    congrArg (fun z : Port n => z i) h
  rw [spectrum,mulVec_diagonal,mulVec_diagonal] at e
  exact mul_left_cancel₀ (by exact_mod_cast (p i).ne' : (s i : ℂ) ≠ 0) e

/-- The two projections of the whole active kernel are injections.
This common parameter space supports both the frame and the flag arguments. -/
theorem graphData (p : ∀ i, 0 < s i) (fit : Fits A (spectrum s) D k) :
    let K := LinearMap.ker (block A (spectrum s) D).mulVecLin
    ∃ X Y : K →ₗ[ℂ] Port n, 2*n ≤ finrank ℂ K + 2*k ∧
      Function.Injective X ∧ Function.Injective Y ∧
      ∀ w, portMap A (X w) + portMap (spectrum s) (Y w) = 0 ∧
        portMap D (Y w) + portMap (spectrum s) (X w) = 0 := by
  let K := LinearMap.ker (block A (spectrum s) D).mulVecLin
  let pr (f : Fin n → Fin n ⊕ Fin n) : K →ₗ[ℂ] Port n :=
    (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap.comp
      ((LinearMap.funLeft ℂ ℂ f).domRestrict K)
  let X := pr Sum.inl
  let Y := pr Sum.inr
  have rel (w : K) : portMap A (X w) + portMap (spectrum s) (Y w) = 0 ∧
      portMap D (Y w) + portMap (spectrum s) (X w) = 0 := by
    have e : block A (spectrum s) D *ᵥ w.val = 0 := w.property
    rw [block,fromBlocks_mulVec,show (spectrum s).transpose = spectrum s by simp [spectrum]] at e
    constructor
    · exact (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).injective (funext fun i => congrFun e (.inl i))
    · rw [add_comm]
      exact (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).injective (funext fun i => congrFun e (.inr i))
  have both (w z : K) (hx : X w = X z) (hy : Y w = Y z) : w = z := by
    apply Subtype.ext
    funext i
    cases i with
    | inl i => exact congrArg (fun v : Port n => v i) hx
    | inr i => exact congrArg (fun v : Port n => v i) hy
  have ix : Function.Injective X := by
    intro w z h
    apply both w z h
    apply activeInj p
    exact add_left_cancel (a := portMap A (X z)) (by rw [(rel z).1,← h,(rel w).1])
  have iy : Function.Injective Y := by
    intro w z h
    apply both w z _ h
    apply activeInj p
    exact add_left_cancel (a := portMap D (Y z)) (by rw [(rel z).2,← h,(rel w).2])
  refine ⟨X,Y,?_,ix,iy,rel⟩
  have d := (block A (spectrum s) D).mulVecLin.finrank_range_add_finrank_ker
  change (block A (spectrum s) D).rank + finrank ℂ K = _ at d
  simp only [Module.finrank_pi,Fintype.card_sum,Fintype.card_fin] at d
  have := fit.2.2
  change 2*n ≤ finrank ℂ K + 2*k
  omega

/-- Every fitting active completion gives two orthonormal lists indexed
by the full nullity. Each pair comes from a single kernel vector up
to a positive relative scale. -/
theorem graphFrames (p : ∀ i, 0 < s i) (fit : Fits A (spectrum s) D k) :
    ∃ (l : ℕ) (x y : Fin l → Port n), 2*n ≤ l + 2*k ∧
      Orthonormal ℂ x ∧ Orthonormal ℂ y ∧ ∀ i, ∃ t : ℝ, 0 < t ∧
      portMap A (x i) = -((t : ℂ) • portMap (spectrum s) (y i)) ∧
      (t : ℂ) • portMap D (y i) = -portMap (spectrum s) (x i) := by
  obtain ⟨X,Y,d,ix,iy,rel⟩ := graphData p fit
  let e := LinearEquiv.ofInjective X ix
  let F : (range X) →ₗ[ℂ] Port n := Y.comp e.symm.toLinearMap
  obtain ⟨b,y,hy,h⟩ := pairedBasis (n := n) (W := ↥(range X)) F (show Function.Injective F from iy.comp e.symm.injective)
  refine ⟨_,fun i => (b i).val,y,?_,b.orthonormal.comp_linearIsometry (range X).subtypeₗᵢ,hy,?_⟩
  · rw [finrank_range_of_inj ix]
    exact d
  · intro i
    obtain ⟨t,ht,a⟩ := h i
    have u : X (e.symm (b i)) = (b i).val := congrArg Subtype.val (e.apply_symm_apply (b i))
    change Y (e.symm (b i)) = _ at a
    have r := rel (e.symm (b i))
    rw [u,a,map_smul,map_smul] at r
    exact ⟨t,ht,eq_neg_of_add_eq_zero_left r.1,eq_neg_of_add_eq_zero_left r.2⟩

end Incidence.Pure
