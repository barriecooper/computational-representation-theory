module

public import CRT.Algebraic.Observation.PurchaseRisk

/-! # A supplied noisy parity sensor

The target multiplies n fair signs. An independent error sign flips
the supplied parity with probability one quarter. Use `posterior` for
the exact projection and `coarseRisk` for its irreducible loss.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Parity
open Finset
variable {n : ℕ}

/-- Individual sign bits and one independent error bit. -/
abbrev State (n : ℕ) := (Fin n → Bool) × Bool

/-- False encodes the positive sign. -/
def sign (b : Bool) : ℝ := if b then -1 else 1

/-- Encode a real sign by one bit. Applied only to values of square one. -/
def bit (z : ℝ) : Bool := if z = 1 then false else true

/-- Every sign code has unit square. -/
theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

/-- Encoding and then decoding a sign is exact. -/
theorem decode {z : ℝ} (h : z ^ 2 = 1) : sign (bit z) = z := by
  have e : (z-1)*(z+1) = 0 := by nlinarith
  rcases mul_eq_zero.mp e with a|a
  · rw [show z = 1 by linarith]; norm_num [bit,sign]
  rw [show z = -1 by linarith]; norm_num [bit,sign]

/-- Target before the sensor noise is applied. -/
def target (s : State n) := ∏ i, sign (s.1 i)

/-- The parity is always a sign. -/
theorem unit (s : State n) : target s ^ 2 = 1 := by
  simp only [target,← Finset.prod_pow,sign_sq,prod_const_one]

/-- A sensor provides this bit directly. No access to its operands is
included in its purchase. -/
def coarse (s : State n) := bit (target s * sign s.2)

/-- The best estimate from the noisy bit alone. -/
def shrink (s : State n) := sign (coarse s) / 2

/-- The coarse sign multiplies the target by exactly the noise sign. -/
theorem signal (s : State n) : sign (coarse s) = target s * sign s.2 :=
  decode (by rw [mul_pow,unit,sign_sq,one_mul])

/-- Full-support product law. Each underlying vector has equal mass. -/
def law (n : ℕ) : Law (State n) where
  mass s := (if s.2 then 1 else 3) / (4 * (Fintype.card (Fin n → Bool) : ℝ))
  pos s := by
    have h : 0 < (Fintype.card (Fin n → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
    split <;> positivity
  total := by
    have h : 0 < (Fintype.card (Fin n → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,sum_const,
      card_univ,nsmul_eq_mul]
    field_simp
    ring

/-- Flip one target bit. Optionally flip the error too, preserving the
supplied coarse observation in that case. -/
def flip (i : Fin n) (noise : Bool) (s : State n) : State n :=
  (fun j => if j = i then !s.1 j else s.1 j, if noise then !s.2 else s.2)

/-- The same flip undoes itself. -/
theorem involution (i : Fin n) (b : Bool) : Function.Involutive (flip i b) := by
  intro s
  apply Prod.ext
  · funext j
    by_cases e : j = i <;> simp [flip,e]
  cases b <;> simp [flip]

/-- Every one-coordinate flip reverses the target. -/
theorem opposite (i : Fin n) (b : Bool) (s : State n) : target (flip i b s) = -target s := by
  unfold target
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ (fun j => sign (s.1 j)) (mem_univ i)]
  have e : (∏ j ∈ univ.erase i, sign ((flip i b s).1 j)) =
      ∏ j ∈ univ.erase i, sign (s.1 j) :=
    prod_congr rfl fun j m => by simp [flip,(mem_erase.mp m).1]
  rw [e,show sign ((flip i b s).1 i) = -sign (s.1 i) by
    cases h : s.1 i <;> norm_num [flip,sign,h],neg_mul]

/-- Pairing states under a flip cancels antisymmetric weighted summands. -/
theorem cancel (i : Fin n) (b : Bool) (v : State n → ℝ)
    (e : ∀ s, v (flip i b s) = -v s) : ∑ s, v s = 0 := by
  have t : ∑ s, v (flip i b s) = ∑ s, v s := Equiv.sum_comp (involution i b).toPerm v
  simp only [e,sum_neg_distrib] at t
  linarith

private theorem same (i : Fin n) (s : State n) : coarse (flip i true s) = coarse s := by
  unfold coarse
  rw [opposite,show sign (flip i true s).2 = -sign s.2 by
    simp only [flip,ite_true]; cases s.2 <;> norm_num [sign],neg_mul_neg]

/-- The supplied bit loses information even though it is a function
of the entire state. -/
theorem strict (hn : 0 < n) : ¬ Determines (@coarse n) target := by
  intro h
  let s : State n := (fun _ => false,false)
  have e := h _ _ (same ⟨0,hn⟩ s)
  rw [opposite] at e
  nlinarith [unit s]

/-- The conditional mean given noisy parity is half the observed sign.
Pairing the two noise levels proves all the normal equations at once. -/
theorem posterior (hn : 0 < n) : (law n).Projection coarse target shrink := by
  refine ⟨fun _ _ e => congrArg (fun b => sign b / 2) e,?_⟩
  intro v hv
  change Determines coarse v at hv
  let i : Fin n := ⟨0,hn⟩
  apply cancel i true
  intro s
  simp only [Pi.sub_apply,shrink,same,hv _ _ (same i s),signal,opposite]
  simp only [law,flip]
  cases s.2 <;> norm_num [sign] <;> ring

/-- Abstention incurs unit expected squared loss. -/
theorem blindRisk (n : ℕ) : (law n).risk target 0 = 1 := by
  simp only [Law.risk,Pi.zero_apply,sub_zero,unit,mul_one,(law n).total]

/-- A single coarse read can attain risk three quarters. -/
theorem coarseRisk (hn : 0 < n) : (law n).risk target shrink = 3/4 := by
  have t := (posterior hn).split ((visible coarse).zero_mem)
  have e : (law n).risk shrink 0 = 1/4 := by
    simp only [Law.risk,Pi.zero_apply,sub_zero,shrink,div_pow,sign_sq,← sum_mul,
      (law n).total]
    norm_num
  rw [blindRisk,e] at t
  linarith

end Incidence.Transcript.Parity
