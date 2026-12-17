module

public import CRT.Algebraic.Deformation.Lifting.BudgetSharing

public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Separate fixed observations from weak rows -/

@[expose] public section
noncomputable section
namespace Incidence.Budget
open LinearMap Linearized Relative Filter
open scoped Topology InnerProductSpace
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  (D : X →ₗ[ℝ] Y) (E : X →ₗ[ℝ] Z)

abbrev Pair (U W : Type) [NormedAddCommGroup U] [NormedAddCommGroup W] :=
  WithLp 2 (U × W)

def rows : X →ₗ[ℝ] Pair Y Z :=
  (WithLp.linearEquiv 2 ℝ (Y × Z)).symm.toLinearMap.comp (D.prod E)

def stack (t : ℝ) := rows D (t • E)

omit [FiniteDimensional ℝ X] in
theorem stack_apply (t : ℝ) (x : X) :
    stack D E t x = WithLp.toLp 2 (D x,t • E x) := rfl

omit [FiniteDimensional ℝ X] in
theorem rows_ker : ker (rows D (0 : X →ₗ[ℝ] Z)) = ker D := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · exact fun h => congrArg WithLp.fst h
  intro h
  change WithLp.toLp 2 (D x,(0 : Z)) = _
  rw [h]
  rfl

theorem residual (s : Y) (w : Z) :
    (range (rows D (0 : X →ₗ[ℝ] Z)))ᗮ.starProjection (WithLp.toLp 2 (s,w)) =
      WithLp.toLp 2 ((range D)ᗮ.starProjection s,w) := by
  rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_orthogonal_val]
  have a : (range (rows D (0 : X →ₗ[ℝ] Z))).starProjection (WithLp.toLp 2 (s,w)) =
      WithLp.toLp 2 ((range D).starProjection s,(0 : Z)) := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · obtain ⟨x,hx⟩ := (range D).starProjection_apply_mem s
      exact ⟨x,by rw [← hx]; rfl⟩
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨x,rfl⟩
    rw [WithLp.prod_inner_apply]
    change inner ℝ (D x) (s - (range D).starProjection s) + inner ℝ (0 : Z) (w - 0) = 0
    rw [inner_zero_left,add_zero]
    exact (Submodule.mem_orthogonal _ _).mp ((range D).sub_starProjection_mem_orthogonal s)
      _ (mem_range_self D x)
  rw [a]
  exact congrArg (fun v : Z => WithLp.toLp 2 (s - (range D).starProjection s,v)) (sub_zero w)

theorem normal (x : ker (rows D (0 : X →ₗ[ℝ] Z))) :
    velocity (rows D 0) (rows 0 E) x = WithLp.toLp 2 ((0 : Y),E x.val) := by
  change (range (rows D 0))ᗮ.starProjection (WithLp.toLp 2 ((0 : Y),E x.val)) = _
  rw [residual,map_zero]

theorem stack_limit (y : Pair Y Z) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun t => value (stack D E t) y (R / |t|)) (𝓝[≠] 0)
      (𝓝 (curve (rows D 0) (rows 0 E) y R)) := by
  let L := fun _ : ℝ => (rows (0 : X →ₗ[ℝ] Y) E).toContinuousLinearMap
  have e (t : ℝ) : stack D E t = path (rows D 0) L t := by
    apply LinearMap.ext
    intro x
    rw [path_apply]
    change WithLp.toLp 2 (D x,t • E x) =
      WithLp.toLp 2 (D x + (0 : Y),(0 : Z) + E (t • x))
    rw [map_smul,zero_add,add_zero]
  simp only [e]
  exact law _ _ _ _ L hR tendsto_const_nhds

end Incidence.Budget
