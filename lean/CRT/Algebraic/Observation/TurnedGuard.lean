module

public import CRT.Algebraic.Observation.SkewTest

/-!
# Protecting the entire cone on a signed adapter

`turnedGuard` certifies every implementation in an operator ball, including
retention. The floor plus a squared response charge is exact for the
nominal design. The monitor stays fixed on physical inputs.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Monitor
open Matrix Module
variable {n l k : ℕ} {A D J : Sq n} {a b τ r ε : ℝ}
open ProjectiveProductPrograms

/-- Both rows measure the expensive component, up to a signed permutation. -/
theorem turnedRows (t : Rotation J) (x y : Fin n → ℂ) :
    response (block 1 J 1) x y ^ 2 = 2 * energy (y - J *ᵥ x) := by
  rw [response,block,fromBlocks_mulVec,one_mulVec,one_mulVec,t.skew,neg_mulVec]
  change size (x + J *ᵥ y) (-(J *ᵥ x) + y) ^ 2 = _
  have e : x + J *ᵥ y = J *ᵥ (y - J *ᵥ x) := by
    rw [mulVec_sub,t.twice,sub_neg_eq_add,add_comm]
  rw [e,size_sq,t.iso,add_comm (-(J *ᵥ x)),← sub_eq_add_neg,two_mul]

/-- The ideal signed bank has a quadratic loss law on every input. -/
theorem turnedLoss (t : Rotation J) (a b : ℝ) (x y : Fin n → ℂ) :
    loss J a b x y = 2*b*(energy x + energy y) +
      (a-b)/2 * response (block 1 J 1) x y ^ 2 := by
  rw [split t,turnedRows t]
  ring

/-- Retain a full port despite gain error, guarding all vectors under
the threshold. The angular penalty uses the inflated threshold. -/
theorem turnedGuard (t : Rotation J) (w : b ≤ a) {W : Table n}
    (e : Near (block 1 J 1) W ε) (h : ε ≤ τ)
    (cap : 2*b+(a-b)/2*(τ+ε)^2 ≤ r) : Contract W J n a b τ r := by
  have safe (x y : Fin n → ℂ) (g : response W x y ≤ τ * size x y) :
      loss J a b x y ≤ r * (energy x + energy y) := by
    have d := pow_le_pow_left₀ (amp_nn _) (e.shift g) 2
    rw [mul_pow,size_sq] at d
    have nn : 0 ≤ energy x + energy y := by rw [← size_sq]; exact sq_nonneg _
    rw [turnedLoss t,response]
    have u := sub_nonneg.mpr w
    linear_combination (a-b)/2*d + (energy x+energy y)*cap
  have quiet (x : Fin n → ℂ) : response W x (J *ᵥ x) ≤ τ * size x (J *ᵥ x) := by
    have z : response (block 1 J 1) x (J *ᵥ x) = 0 := by
      rw [← sq_eq_zero_iff,turnedRows t]
      simp [energy]
    have d := e.symm.shift (τ := 0) (x := x) (y := J *ᵥ x) (by rw [z,zero_mul])
    rw [zero_add] at d
    exact d.trans (mul_le_mul_of_nonneg_right h (amp_nn _))
  exact ⟨⟨LinearMap.id,J.mulVecLin,fun _ _ g => congrArg Prod.fst g,quiet,
    fun x => safe _ _ (quiet x)⟩,safe⟩

/-- An actual complex program bought at half the port width works uniformly
against all subsequent errors of the specified size. -/
theorem turnedProgram (t : Rotation J) (w : b ≤ a) (q : n = 2*k) (h : ε ≤ τ)
    (cap : 2*b+(a-b)/2*(τ+ε)^2 ≤ r) :
    ∃ p : TupleProgram (n+n) k Unit, polar n p = block 1 J 1 ∧
      ∀ W, Near (polar n p) W ε → Contract W J n a b τ r := by
  obtain ⟨p,d,_⟩ := (bank 1 J 1).mp (fitOrthogonal (orthogonal t) q)
  refine ⟨p,d,?_⟩
  rw [d]
  exact fun _ e => turnedGuard t w e h cap

end Incidence.Pure.Monitor
