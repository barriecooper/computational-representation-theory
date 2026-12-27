module

public import CRT.Algebraic.Deformation.Lifting.RowRigidity

/-!
# Two tails on a three-node circle
Use triangleColumns to inspect the actual inverse rows. The leading two
nuisance powers are reduced separately before taking absolute values.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open Matrix Polynomial
open scoped ComplexConjugate
variable {n : ℕ} {z : Fin n → ℂ} {H L δ : ℝ} {E : (Fin n → ℂ) → Prop}
variable {r : ℝ}

/-- Each row pays for both the full tail and reproduction of its own monomial. -/
theorem rowFloor (hn : 2 ≤ n) (hr : 0 < r) (hp : 0 ≤ H) (hd : 0 ≤ δ)
    (circle : ∀ j, ‖z j‖ = r) (noise : Noise E δ)
    (f : Possible z H E L) (k : Fin n) :
    (∑ l, ‖((nodeMatrix z)⁻¹ * high z) k l‖)*H + δ/r^k.val ≤ L := by
  have i := distinct hn hp (noise.inside 0 (fun _ => by simpa using hd)) f
  obtain ⟨F,t⟩ := f
  have g : Possible z H (Caps (fun _ => δ)) L :=
    ⟨F,fun p a e b => t p a e (noise.inside e b)⟩
  have w := (nodeBox hn hp (fun _ => hd) i).mp g k
  simp only [price,boxCost,← Finset.sum_mul] at w
  apply le_trans _ w
  apply add_le_add le_rfl
  have b := norm_sum_le Finset.univ (fun j => (nodeMatrix z)⁻¹ k j * z j^k.val)
  rw [reproduce hn i,ite_eq_left rfl,norm_one] at b
  simp only [norm_mul,norm_pow,circle,← Finset.sum_mul] at b
  rw [div_le_iff₀ (by positivity),mul_right_comm]
  exact le_mul_of_one_le_left hd b

/-- Three elementary symmetric functions, in the original scale. -/
def triSum (u : Fin 3 → ℂ) := u 0 + u 1 + u 2

/-- Pair coefficient of the monic cubic. -/
def triPair (u : Fin 3 → ℂ) := u 0*u 1 + u 1*u 2 + u 2*u 0

/-- Product of the three nodes. -/
def triProd (u : Fin 3 → ℂ) := u 0*u 1*u 2

variable {u : Fin 3 → ℂ}

/-- Both columns of the nuisance matrix, including the fourth-power slope. -/
theorem triangleColumns (inj : Function.Injective u) :
    let B := (nodeMatrix u)⁻¹ * high u
    let s := triSum u
    let b := triPair u
    let p := triProd u
    (∀ k, B k 0 = ![p,-b,s] k) ∧
      (∀ k, B k 1 = ![s*p,p-s*b,s^2-b] k) := by
  intro B s b p
  have step (l : Fin (3-1)) (x : Fin 3 → ℂ)
      (e : ∀ j, x 0 + x 1*u j + x 2*u j^2 = u j^(3+l.val)) :
      ∀ k, B k l = x k := by
    have w : nodeMatrix u *ᵥ x = fun j => high u j l := by
      funext j
      simp only [nodeMatrix,mulVec,dotProduct,Fin.sum_univ_succ,high,← e j]
      norm_num
      ring
    have h := congrArg (fun y => (nodeMatrix u)⁻¹ *ᵥ y) w
    simp only [mulVec_mulVec,nonsing_inv_mul _
      ((isUnit_iff_isUnit_det _).mp ((nodeUnit (by decide : 2 ≤ 3)).mpr inj)),one_mulVec] at h
    intro k
    exact (congrFun h k).symm
  constructor
  · apply step
    intro j
    fin_cases j <;> norm_num [s,b,p,triSum,triProd,triPair] <;> ring
  apply step
  intro j
  fin_cases j <;> norm_num [s,b,p,triSum,triProd,triPair] <;> ring

/-- On a circle the pair coefficient is the conjugate sum times the product
divided by the radius squared. -/
theorem pairIdentity (circle : ∀ j, ‖u j‖ = r) :
    triPair u * (r:ℂ)^2 = triProd u * conj (triSum u) := by
  have e (j) : u j * conj (u j) = (r:ℂ)^2 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,circle];push_cast;rfl
  unfold triPair triProd triSum
  rw [map_add,map_add]
  linear_combination -(u 1*u 2)*e 0 - (u 2*u 0)*e 1 - (u 0*u 1)*e 2

end Incidence.BilinearTensor.Noisy
