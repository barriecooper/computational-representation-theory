module

public import CRT.Algebraic.Observation.SkewTest
public import CRT.Algebraic.Observation.KernelReturn

/-!
# Conditioning the conserved return

For identity pins, `graphResidual` lifts a near fixed vector back to
the physical wires. Conversely `returnGain` prices the elimination on
both sides. Its input is a minimum singular gain, not an eigenvalue gap.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Monitor
open Matrix Module
variable {n l k : ℕ} {A D J : Sq n} {a b τ r ε : ℝ}
open Kernel

private theorem triangle (x y : Fin n → ℂ) : amp (x+y) ≤ amp x + amp y := by
  simpa using amp_triangle (x+y) y

private theorem under (x y : Fin n → ℂ) : amp x ≤ size x y ∧ amp y ≤ size x y := by
  have z : 0 ≤ size x y := amp_nn _
  constructor <;> apply le_of_sq_le_sq _ z <;> rw [amp_sq,size_sq] <;>
    unfold energy <;> simp only [le_add_iff_nonneg_left,le_add_iff_nonneg_right] <;> positivity

private theorem bound {c : ℝ} (a : Op A c) (x : Fin n → ℂ) :
    amp (A *ᵥ x) ≤ c * amp x := by
  apply le_of_sq_le_sq _ (mul_nonneg a.1 (amp_nn _))
  rw [mul_pow,amp_sq,amp_sq]
  exact a.2 x

/-- Lift on the exact upper graph. This includes the size of the
lifted input on the left when converted into a relative threshold. -/
theorem graphResidual (A D : Sq n) (x : Fin n → ℂ) :
    response (block A 1 D) x (-(A *ᵥ x)) = amp ((1-roundTrip A 1 D) *ᵥ x) := by
  rw [← sq_eq_sq₀ (show 0 ≤ response (block A 1 D) x (-(A *ᵥ x)) from amp_nn _) (amp_nn _)]
  rw [response,block,fromBlocks_mulVec,transpose_one,one_mulVec,one_mulVec]
  change size (A *ᵥ x + -(A *ᵥ x)) (x + D *ᵥ -(A *ᵥ x)) ^ 2 = _
  rw [size_sq,amp_sq,roundTrip,transpose_one,inv_one,one_mul,one_mul,
    sub_mulVec,one_mulVec,← mulVec_mulVec,mulVec_neg,add_neg_cancel]
  simp [energy,sub_eq_add_neg]

/-- Approximate elimination. The response in the first row is amplified
by the lower pure block before subtraction. -/
theorem eliminateBound {d : ℝ} (hd : Op D d) (A : Sq n) (x y : Fin n → ℂ) :
    amp ((1-roundTrip A 1 D) *ᵥ x) ≤ (1+d)*response (block A 1 D) x y := by
  have e : (1-roundTrip A 1 D) *ᵥ x = (x + D *ᵥ y) + -(D *ᵥ (A *ᵥ x + y)) := by
    rw [roundTrip,transpose_one,inv_one,one_mul,one_mul,
      sub_mulVec,one_mulVec,← mulVec_mulVec,mulVec_add]
    abel
  rw [e,response,block,fromBlocks_mulVec,transpose_one,one_mulVec,one_mulVec,add_mul,one_mul]
  have h := under (A *ᵥ x+y) (x+D *ᵥ y)
  apply (triangle _ _).trans
  rw [show ∀ z : Fin n → ℂ, amp (-z) = amp z by intro z; simp [amp]]
  exact add_le_add h.2 ((bound hd _).trans (mul_le_mul_of_nonneg_left h.1 hd.1))

/-- Lower bound for the whole polar gain from a certified return residual.
The two pure caps pay for projecting and lifting. No normality is used. -/
theorem returnGain {c d g : ℝ} (hc : Op A c) (hd : Op D d) (hg : 0 ≤ g)
    (sep : ∀ x, g * amp x ≤ amp ((1-roundTrip A 1 D) *ᵥ x)) (x y : Fin n → ℂ) :
    g * size x y ≤ (g + (1+c)*(1+d)) * response (block A 1 D) x y := by
  have h : size x y ≤ amp x + amp y := by
    apply le_of_sq_le_sq _ (add_nonneg (amp_nn _) (amp_nn _))
    rw [size_sq,add_sq,amp_sq,amp_sq]
    unfold energy
    linarith [mul_nonneg (amp_nn x) (amp_nn y)]
  have f : amp (A *ᵥ x + y) ≤ response (block A 1 D) x y := by
    rw [response,block,fromBlocks_mulVec,transpose_one,one_mulVec,one_mulVec]
    exact (under _ (x+D *ᵥ y)).1
  have u := triangle (A *ᵥ x+y) (-(A *ᵥ x))
  rw [add_comm (A *ᵥ x),add_neg_cancel_right,add_comm y,
    show ∀ z : Fin n → ℂ, amp (-z) = amp z by intro z; simp [amp]] at u
  have v : size x y ≤ response (block A 1 D) x y + (1+c)*amp x := by
    linarith [bound hc x]
  have z := (sep x).trans (eliminateBound hd A x y)
  have t := hc.1
  linear_combination g*v + (1+c)*z

end Incidence.Pure.Monitor
