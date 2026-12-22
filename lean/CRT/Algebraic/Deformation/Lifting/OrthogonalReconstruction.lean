module

public import CRT.Algebraic.Deformation.Lifting.OverlapHodge
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Orthogonal reconstruction on the active space

Project to the image and invert on the kernel complement. Start with
`reconstruct_image` for the response and `positive_gap` for quantitative control.
-/

@[expose] public section

namespace Incidence.Linearized

open scoped RealInnerProductSpace

noncomputable section

section RealMetric

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ W]

theorem affine_lift_squared_objective (A : V →ₗ[ℝ] W) (b : W) (v : V) :
    ‖v‖^2 + ‖A v + b‖^2 =
      inner ℝ v ((LinearMap.id + (LinearMap.adjoint A).comp A : V →ₗ[ℝ] V) v) +
        2 * inner ℝ v (LinearMap.adjoint A b) + ‖b‖^2 := by
  rw [norm_add_sq_real]
  simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, inner_add_right,
    LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  ring

theorem affine_lift_metric_positive (A : V →ₗ[ℝ] W) {v : V} (hv : v ≠ 0) :
    0 < inner ℝ v ((LinearMap.id + (LinearMap.adjoint A).comp A : V →ₗ[ℝ] V) v) := by
  simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, inner_add_right,
    LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have hp := norm_pos_iff.mpr hv
  positivity

end RealMetric

variable {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [FiniteDimensional 𝕜 X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
  (D : X →ₗ[𝕜] Y)

/-- The differential restricted to the orthogonal complement of its kernel
takes values in its actual range and has a unique inverse there. -/
def rangeEquiv : D.kerᗮ ≃ₗ[𝕜] D.range := by
  let L : D.kerᗮ →ₗ[𝕜] D.range := (D.comp D.kerᗮ.subtype).codRestrict _
    (fun x => LinearMap.mem_range_self D x.val)
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have he : D x.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have hi := (D.ker.mem_orthogonal _).mp x.property x.val (LinearMap.mem_ker.mpr he)
    exact Subtype.ext ((inner_self_eq_zero (𝕜 := 𝕜)).mp hi)
  · rintro ⟨_,x,rfl⟩
    refine ⟨D.kerᗮ.orthogonalProjectionOnto x, Subtype.ext ?_⟩
    change D (D.kerᗮ.starProjection x) = D x
    have hz := (LinearMap.mem_ker.mp (D.ker.starProjection_apply_mem x))
    rw [Submodule.starProjection_orthogonal_val, map_sub, hz, sub_zero]

/-- The active equivalence evaluates by the original map. -/
theorem rangeEquiv_apply (u : D.kerᗮ) : (rangeEquiv D u).val = D u.val := rfl

/-- Lift the orthogonal image projection using the kernel complement. -/
def reconstruct (y : Y) : D.kerᗮ :=
  (rangeEquiv D).symm (D.range.orthogonalProjectionOnto y)

/-- The projected range inverse is linear in the datum. -/
def reconstructLinear : Y →ₗ[𝕜] D.kerᗮ :=
  (rangeEquiv D).symm.toLinearMap.comp D.range.orthogonalProjectionOnto.toLinearMap

/-- The linear reconstruction agrees with the chosen pointwise lift. -/
theorem reconstructLinear_apply (y : Y) : reconstructLinear D y = reconstruct D y := rfl

/-- The reconstructed response is the nearest point in the image. -/
theorem reconstruct_image (y : Y) : D (reconstruct D y).val = D.range.starProjection y :=
  congrArg Subtype.val ((rangeEquiv D).apply_symm_apply _)

/-- Split squared error into irreducible and in-image parts. -/
theorem reconstruction_pythagoras (y : Y) (x : X) :
    ‖y-D x‖^2 = ‖y-D (reconstruct D y).val‖^2 + ‖D (reconstruct D y).val-D x‖^2 := by
  rw [reconstruct_image]
  have h := (D.range.mem_orthogonal _).mp (D.range.sub_starProjection_mem_orthogonal y)
    (D.range.starProjection y-D x)
    (D.range.sub_mem (D.range.starProjection_apply_mem y) (LinearMap.mem_range_self D x))
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  rw [sub_add_sub_cancel'] at hp
  simpa only [pow_two, add_comm] using hp

/-- Every other lift adds its squared kernel displacement. -/
theorem reconstruction_minimum_norm (y : Y) (x : X)
    (h : D x = D (reconstruct D y).val) :
    ‖x‖^2 = ‖(reconstruct D y).val‖^2 + ‖x-(reconstruct D y).val‖^2 := by
  have hd : x-(reconstruct D y).val ∈ D.ker := by
    apply LinearMap.mem_ker.mpr
    rw [map_sub, h, sub_self]
  have ho := (D.ker.mem_orthogonal _).mp (reconstruct D y).property _ hd
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rw [sub_add_cancel] at hp
  simpa only [pow_two, add_comm] using hp

/-- Eliminate a compatible linear fibre before minimizing the joint
squared norm. The remaining constraint is a set of retained coordinates. -/
theorem affine_fibre_minimizer_iff {V : Type*} [NormedAddCommGroup V] [Module 𝕜 V]
    (A : V →ₗ[𝕜] Y) (b : Y) (S : Set V) (hS : ∀ v ∈ S, A v + b ∈ D.range)
    (v : V) (w : X) (hv : v ∈ S) (hw : D w = A v + b) :
    (∀ u ∈ S, ∀ x, D x = A u + b → ‖v‖^2 + ‖w‖^2 ≤ ‖u‖^2 + ‖x‖^2) ↔
      w = (reconstruct D (A v + b)).val ∧
      ∀ u ∈ S, ‖v‖^2 + ‖(reconstruct D (A v + b)).val‖^2 ≤
        ‖u‖^2 + ‖(reconstruct D (A u + b)).val‖^2 := by
  have lift_spec (u : V) (hu : u ∈ S) :
      D (reconstruct D (A u + b)).val = A u + b := by
    rw [reconstruct_image]
    exact D.range.starProjection_eq_self_iff.mpr (hS u hu)
  have fibre (u : V) (hu : u ∈ S) (x : X) (hx : D x = A u + b) :=
    reconstruction_minimum_norm D (A u + b) x (hx.trans (lift_spec u hu).symm)
  constructor
  · intro h
    have he := h v hv _ (lift_spec v hv)
    have hz : ‖w - (reconstruct D (A v + b)).val‖ = 0 := by
      nlinarith [fibre v hv w hw, norm_nonneg (w - (reconstruct D (A v + b)).val)]
    have eq := sub_eq_zero.mp (norm_eq_zero.mp hz)
    refine ⟨eq, fun u hu => ?_⟩
    simpa only [← eq] using h u hu _ (lift_spec u hu)
  · rintro ⟨rfl,h⟩ u hu x hx
    have he := h u hu
    nlinarith [fibre u hu x hx, sq_nonneg ‖x - (reconstruct D (A u + b)).val‖]

theorem affine_fibre_reconstruct {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (A : V →ₗ[𝕜] Y) (b : Y) (v : V) :
    (reconstruct D (A v + b)).val =
      ((D.kerᗮ.subtype.comp (reconstructLinear D)).comp A) v + (reconstruct D b).val := by
  change (reconstructLinear D (A v + b)).val =
    (reconstructLinear D (A v)).val + (reconstructLinear D b).val
  rw [map_add]
  rfl

/-- The transported squared objective has a unique minimum on any
nonempty affine set presented as a translate of a linear subspace. -/
theorem affine_objective_existsUnique {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (S : Submodule ℝ V) (v₀ : V) (A : V →ₗ[ℝ] W) (b : W) :
    ∃! s : S, ∀ z : S,
      ‖v₀+s.val‖^2 + ‖A (v₀+s.val)+b‖^2 ≤ ‖v₀+z.val‖^2 + ‖A (v₀+z.val)+b‖^2 := by
  let L : S →ₗ[ℝ] WithLp 2 (V × W) :=
    (WithLp.linearEquiv 2 ℝ (V × W)).symm.toLinearMap.comp
      (S.subtype.prod (A.comp S.subtype))
  let y : WithLp 2 (V × W) := WithLp.toLp 2 (-v₀,-(A v₀+b))
  let s₀ := (reconstruct (𝕜 := ℝ) L y).val
  have hL : Function.Injective L := by
    intro u v he
    apply Subtype.ext
    exact congrArg WithLp.fst he
  have hn (s : S) : ‖y - L s‖^2 = ‖v₀+s.val‖^2 + ‖A (v₀+s.val)+b‖^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖-v₀-s.val‖^2 + ‖-(A v₀+b)-A s.val‖^2 = _
    rw [show -v₀-s.val = -(v₀+s.val) by abel,
      show -(A v₀+b)-A s.val = -(A (v₀+s.val)+b) by rw [map_add]; abel]
    simp only [norm_neg]
  have hp (s : S) : ‖y - L s‖^2 = ‖y - L s₀‖^2 + ‖L s₀ - L s‖^2 :=
    reconstruction_pythagoras (𝕜 := ℝ) L y s
  refine ⟨s₀,fun z => ?_,fun z hz => ?_⟩
  · rw [← hn,← hn,hp z]
    linarith only [sq_nonneg ‖L s₀ - L z‖]
  · have h := hz s₀
    rw [← hn,← hn,hp z] at h
    have he : ‖L s₀ - L z‖ = 0 := by nlinarith only [h,sq_nonneg ‖L s₀ - L z‖]
    exact (hL (sub_eq_zero.mp (norm_eq_zero.mp he))).symm

/-- Finite-dimensional inverse continuity provides a positive lower bound
on the kernel complement, also when the complement is trivial. -/
theorem positive_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ u : D.kerᗮ, c * ‖u‖ ≤ ‖D u.val‖ := by
  let L := (rangeEquiv D).symm.toLinearMap.toContinuousLinearMap
  have hc : 0 < ‖L‖ + 1 := by positivity
  refine ⟨(‖L‖ + 1)⁻¹, inv_pos.mpr hc, fun u => ?_⟩
  have h := L.le_opNorm (rangeEquiv D u)
  change ‖(rangeEquiv D).symm (rangeEquiv D u)‖ ≤ ‖L‖ * ‖D u.val‖ at h
  rw [LinearEquiv.symm_apply_apply] at h
  rw [← div_eq_inv_mul, div_le_iff₀ hc]
  nlinarith [norm_nonneg (D u.val)]

/-- A lower bound on active gain gives a Lipschitz reconstruction bound. -/
theorem reconstruction_stable (c : ℝ) (hc : 0 < c)
    (hg : ∀ u : D.kerᗮ, c * ‖u‖ ≤ ‖D u.val‖) (y z : Y) :
    ‖reconstruct D y - reconstruct D z‖ ≤ ‖y-z‖ / c := by
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm]
  refine (hg _).trans ?_
  change ‖D ((reconstruct D y).val-(reconstruct D z).val)‖ ≤ _
  rw [map_sub, reconstruct_image, reconstruct_image, ← map_sub]
  exact D.range.norm_starProjection_apply_le _

/-- The projected lift tests feasibility at any squared residual threshold. -/
theorem reconstruction_threshold (y : Y) (B : ℝ) :
    (∃ x : X, ‖y-D x‖^2 ≤ B) ↔ ‖y-D (reconstruct D y).val‖^2 ≤ B := by
  constructor
  · rintro ⟨x,hx⟩
    rw [reconstruction_pythagoras D y x] at hx
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hx
  · exact fun h => ⟨(reconstruct D y).val,h⟩

/-- A marked correction subspace gives its own least-squares threshold.
Enlarging the mark increases the set of allowed corrections. -/
theorem marked_threshold_mono (F G : Submodule 𝕜 X) (h : F ≤ G) (y : Y) :
    let dF := D.comp F.subtype
    let dG := D.comp G.subtype
    ‖y-dG (reconstruct dG y).val‖^2 ≤ ‖y-dF (reconstruct dF y).val‖^2 := by
  intro dF dG
  apply (reconstruction_threshold dG y _).mp
  let u := (reconstruct dF y).val
  exact ⟨⟨u.val,h u.property⟩, le_rfl⟩


end

end Incidence.Linearized
