module

public import CRT.Algebraic.Observation.PlaneEquality

/-!
# A phase test on every saved product

For isometric mixed wiring, twisting the first port of a kernel vector
has an exactly known gain. `phaseLower` averages opposite twists to
bound the full cone even for a completely unknown pure completion.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Monitor
open Matrix Module
variable {n l k : ℕ} {A D J : Sq n} {a b τ r ε : ℝ}
variable {B : Sq n} {ζ : ℂ}

private theorem scaleEnergy (z : ℂ) (x : Fin n → ℂ) :
    energy (z • x) = ‖z‖^2 * energy x := by simp [energy,Finset.mul_sum,mul_pow]

private theorem average (h : ‖ζ‖ = 1) (y v : Fin n → ℂ) :
    energy (y - ζ • v) + energy (y - star ζ • v) =
      ‖ζ-1‖^2 * (energy y + energy v) + 2*ζ.re * energy (y-v) := by
  have p : ζ.re*ζ.re + ζ.im*ζ.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,h,one_pow]
  simp only [energy,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.star_def,Complex.sq_norm,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,
    Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im]
  linear_combination ((v i).re^2 + (v i).im^2 - (y i).re^2 - (y i).im^2)*p

/-- Both mixed directions preserve the physical norm. This includes
unitary mixed tables, without assuming anything about the pure gains. -/
def Rigid (B : Sq n) :=
  (∀ v, energy (B *ᵥ v) = energy v) ∧ ∀ v, energy (B.transpose *ᵥ v) = energy v

/-- Testing one kernel vector with a relative phase has known response
regardless of how the program was assembled. -/
theorem twist (u : Rigid B) {x y : Fin n → ℂ}
    (e : block A B D *ᵥ Sum.elim x y = 0) (z : ℂ) :
    response (block A B D) (z • x) y ^ 2 = ‖z-1‖^2 * (energy x + energy y) := by
  rw [block,fromBlocks_mulVec] at e
  have left : A *ᵥ x + B *ᵥ y = 0 := funext fun i => congrFun e (.inl i)
  have right : B.transpose *ᵥ x + D *ᵥ y = 0 := funext fun i => congrFun e (.inr i)
  rw [response,block,fromBlocks_mulVec]
  change size (A *ᵥ (z • x) + B *ᵥ y) (B.transpose *ᵥ (z • x) + D *ᵥ y)^2 = _
  rw [mulVec_smul,mulVec_smul,eq_neg_of_add_eq_zero_left left,eq_neg_of_add_eq_zero_right right]
  have g (v : Fin n → ℂ) : z • v + -v = (z-1) • v := by rw [sub_smul,one_smul,sub_eq_add_neg]
  rw [show z • -(B *ᵥ y) + B *ᵥ y = (z-1) • -(B *ᵥ y) by rw [← g,neg_neg],g,
    size_sq,scaleEnergy,scaleEnergy,u.2]
  have r : energy (-(B *ᵥ y)) = energy y := by simpa [energy] using u.1 y
  rw [r,add_comm,mul_add]

/-- The price for safety on all small responses is at least a quadratic
charge above the floor, up to the midpoint. No spectral cutoff gap. -/
theorem phaseLower (t : Rotation J) (u : Rigid B) (w : b ≤ a)
    (h : ‖ζ‖ = 1) (re : 0 ≤ ζ.re) (d : ‖ζ-1‖ ≤ τ)
    {x y : Fin n → ℂ} (e : block A B D *ᵥ Sum.elim x y = 0)
    (nz : 0 < energy x + energy y) (c : Contract (block A B D) J l a b τ r) :
    2*b + (a-b)/2*‖ζ-1‖^2 ≤ r := by
  have price (z : ℂ) (p : ‖z‖ = 1) (g : ‖z-1‖ ≤ τ) :
      2*b*(energy x + energy y) + (a-b)*energy (y-z • (J *ᵥ x)) ≤
        r*(energy x + energy y) := by
    have q : energy (z • x) = energy x := by rw [scaleEnergy,p,one_pow,one_mul]
    have m : response (block A B D) (z • x) y ≤ τ * size (z • x) y := by
      apply ofSquare ((norm_nonneg _).trans g)
      rw [twist u e,q]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) g 2) nz.le
    have f := c.2 _ _ m
    rwa [split t,mulVec_smul,q] at f
  have j : ‖star ζ-1‖ ≤ τ := by rw [← star_one (R := ℂ),← star_sub,norm_star]; exact d
  have k := add_le_add (price ζ h d) (price (star ζ) (by simpa using h) j)
  rw [add_add_add_comm,← mul_add (a-b),average h,t.iso] at k
  apply (mul_le_mul_iff_left₀ nz).mp
  have g := sub_nonneg.mpr w
  have ne : 0 ≤ energy (y-J *ᵥ x) := by unfold energy; positivity
  linear_combination k/2 + (a-b)*ζ.re*ne

end Incidence.Pure.Monitor
