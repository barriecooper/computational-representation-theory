module

public import CRT.Algebraic.Observation.NetworkStencil

/-!
# Finite quadratic design
A residual orthogonal to both nuisance columns certifies the least distance.
-/

@[expose] public section
noncomputable section
namespace Incidence.Design
open scoped InnerProductSpace
variable {I : Type} [Fintype I]

/-- Residual after fitting a complex affine function. -/
def loss (y : I → ℝ) (a b : ℂ) :=
  ∑ i, ‖(y i : ℂ)^2 - (a+b*y i)‖^2

/-- Squared distance to the nuisance span. -/
def distanceSq (y : I → ℝ) := ⨅ a : ℂ, ⨅ b : ℂ, loss y a b

theorem candidate (y : I → ℝ) (a b : ℂ) : distanceSq y ≤ loss y a b := by
  have h (x z : ℂ) : 0 ≤ loss y x z := by unfold loss; positivity
  exact (ciInf_le ⟨0,by rintro _ ⟨x,rfl⟩; exact le_ciInf (h x)⟩ a).trans
    (ciInf_le ⟨0,by rintro _ ⟨z,rfl⟩; exact h a z⟩ b)

/-- Uniform Chebyshev bound, allowing arbitrary repetitions. -/
theorem ceiling (y : I → ℝ) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 2) :
    distanceSq y ≤ Fintype.card I / (4 : ℝ) := by
  apply (candidate y (-1/2) 2).trans
  have h (i : I) : ‖(y i : ℂ)^2 - (-1/2+2*y i)‖^2 ≤ 1/4 := by
    have e : (y i : ℂ)^2 - (-1/2+2*y i) = ↑((y i-1)^2-1/2 : ℝ) := by push_cast; ring
    rw [e,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    obtain ⟨a,b⟩ := hy i
    have k : (y i-1)^2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg (y i-1)) (sub_nonneg.mpr k)]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans (by simp; linarith)

/-- Sorted triple, including collapsed gaps. -/
theorem triple (x y z : ℝ) (a : x ≤ y) (b : y ≤ z) (c : z-x ≤ 2) :
    distanceSq ![x,y,z] ≤ 2/3 := by
  let p := (y-x)*(z-y)
  have hp : 0 ≤ p := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)
  have u : p ≤ 1 := by unfold p; nlinarith [sq_nonneg (x+z-2*y)]
  apply (candidate _ (-(x : ℂ)*z-p/3) (x+z)).trans
  simp only [loss,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  norm_num [pow_two]
  unfold p at *
  nlinarith [mul_self_le_mul_self hp u]

/-- Balanced four-point block. -/
def block : Fin 4 → ℝ := ![0,1,1,2]

theorem balanced (J : Type) [Fintype J] :
    distanceSq (fun i : J × Fin 4 => block i.2) = Fintype.card J := by
  apply le_antisymm
  · apply (ceiling _ (by rintro ⟨_,i⟩; fin_cases i <;> norm_num [block,Set.mem_Icc])).trans
    simp
  apply le_ciInf; intro a
  apply le_ciInf; intro b
  rw [loss,Fintype.sum_prod_type]
  suffices h : 1 ≤ loss block a b by
    simpa [loss] using Finset.sum_le_sum (s := Finset.univ) (fun _ : J => fun _ => h)
  simp only [loss,Fin.sum_univ_succ,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  norm_num [block]
  nlinarith [sq_nonneg (a.re+b.re-3/2),sq_nonneg (b.re-2),
    sq_nonneg (a.im+b.im),sq_nonneg b.im]

/-- The midpoint stencil meets the global three-reading bound. -/
theorem midpoint : distanceSq ![0,1,2] = 2/3 := by
  apply le_antisymm (triple _ _ _ (by norm_num) (by norm_num) (by norm_num))
  apply le_ciInf; intro a
  apply le_ciInf; intro b
  simp only [loss,Fin.sum_univ_three,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  norm_num
  nlinarith [sq_nonneg (a.re+b.re-5/3),sq_nonneg (b.re-2),
    sq_nonneg (a.im+b.im),sq_nonneg b.im]

end Incidence.Design
