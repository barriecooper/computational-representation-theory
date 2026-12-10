module

public import CRT.Algebraic.Feedback.Singular

@[expose] public section

namespace Incidence.AffineFeedback

open Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

def conjugate (T : (Matrix ι ι R)ˣ) (A : Matrix ι ι R) : Matrix ι ι R :=
  T.val * A * (↑T⁻¹ : Matrix ι ι R)

theorem conjugate_intertwines (T : (Matrix ι ι R)ˣ) (A : Matrix ι ι R) :
    conjugate T A * T.val = T.val * A := by
  rw [conjugate, mul_assoc, Units.inv_mul, mul_one]

theorem conjugate_pow (T : (Matrix ι ι R)ˣ) (A : Matrix ι ι R) (n : Nat) :
    conjugate T A ^ n = conjugate T (A ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, conjugate, mul_one, Units.mul_inv]
  | succ n ih =>
    rw [pow_succ', ih]
    change conjugate T A * (T.val * A ^ n * (↑T⁻¹ : Matrix ι ι R)) = _
    rw [← mul_assoc, ← mul_assoc, conjugate_intertwines]
    simp only [conjugate, pow_succ', Matrix.mul_assoc]

theorem state_conjugate (T : (Matrix ι ι R)ˣ) (A : Matrix ι ι R)
    (b : Nat → ι → R) (initial : ι → R) (n : Nat) :
    state (conjugate T A) (fun k => T.val *ᵥ b k) (T.val *ᵥ initial) n =
      T.val *ᵥ state A b initial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state, state, ih, mulVec_add, mulVec_mulVec, mulVec_mulVec, conjugate_intertwines]

theorem residual_conjugate (T : (Matrix ι ι R)ˣ) (A : Matrix ι ι R) (z : ι → R) :
    residual (conjugate T A) (T.val *ᵥ z) = T.val *ᵥ residual A z := by
  simp only [residual, Matrix.mulVecLin_apply]
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, conjugate_intertwines]

def transportEquilibrium (T : (Matrix ι ι R)ˣ) (A : Matrix ι ι R) (b : ι → R) :
    Fibre (residual A) b ≃ Fibre (residual (conjugate T A)) (T.val *ᵥ b) where
  toFun z := ⟨T.val *ᵥ z.val, by rw [residual_conjugate, z.property]⟩
  invFun z := ⟨↑T⁻¹ *ᵥ z.val, by
    have h := residual_conjugate T A (↑T⁻¹ *ᵥ z.val)
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, z.property] at h
    have back := congrArg (fun x => (↑T⁻¹ : Matrix ι ι R) *ᵥ x) h
    simpa only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] using back.symm⟩
  left_inv z := Subtype.ext (by simp [Matrix.mulVec_mulVec])
  right_inv z := Subtype.ext (by simp [Matrix.mulVec_mulVec])

/-- The same change of coordinates descends to the obstruction space.
Both maps are induced by the corresponding linear map on forcing vectors. -/
def transportCokernel (T : (Matrix ι ι R)ˣ) (A : Matrix ι ι R) :
    ((ι → R) ⧸ LinearMap.range (residual A)) ≃ₗ[R]
      ((ι → R) ⧸ LinearMap.range (residual (conjugate T A))) := by
  let L := residual A
  let L' := residual (conjugate T A)
  have forward : LinearMap.range L ≤ (LinearMap.range L').comap T.val.mulVecLin := by
    rintro _ ⟨z, rfl⟩
    exact ⟨T.val *ᵥ z, residual_conjugate T A z⟩
  have backward : LinearMap.range L' ≤
      (LinearMap.range L).comap (↑T⁻¹ : Matrix ι ι R).mulVecLin := by
    rintro _ ⟨z, rfl⟩
    have hz : L' z = T.val *ᵥ (↑T⁻¹ *ᵥ L' z) := by
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    let preimage := (transportEquilibrium T A (↑T⁻¹ *ᵥ L' z)).symm ⟨z, hz⟩
    exact ⟨preimage.val, preimage.property⟩
  refine LinearEquiv.ofLinearMap ((LinearMap.range L).mapQ (LinearMap.range L') _ forward)
    ((LinearMap.range L').mapQ (LinearMap.range L) _ backward) ?_ ?_
  all_goals
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk (_ *ᵥ (_ *ᵥ x)) = Submodule.Quotient.mk x
    simp only [Matrix.mulVec_mulVec, Units.mul_inv, Units.inv_mul, Matrix.one_mulVec]

@[simp] theorem transportCokernel_forcingClass (T : (Matrix ι ι R)ˣ) (A : Matrix ι ι R)
    (b : ι → R) :
    transportCokernel T A (forcingClass (residual A) b) =
      forcingClass (residual (conjugate T A)) (T.val *ᵥ b) := rfl

theorem forcingClass_conjugate_zero_iff (T : (Matrix ι ι R)ˣ) (A : Matrix ι ι R)
    (b : ι → R) :
    forcingClass (residual (conjugate T A)) (T.val *ᵥ b) = 0 ↔
      forcingClass (residual A) b = 0 := by
  rw [forcingClass_eq_zero_iff, forcingClass_eq_zero_iff]
  let e := transportEquilibrium T A b
  exact ⟨fun ⟨z⟩ => ⟨e.symm z⟩, fun ⟨z⟩ => ⟨e z⟩⟩

theorem mem_kernel_conjugate_iff (T : (Matrix ι ι R)ˣ) (A : Matrix ι ι R)
    (z : ι → R) :
    T.val *ᵥ z ∈ LinearMap.ker (residual (conjugate T A)) ↔
      z ∈ LinearMap.ker (residual A) := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker, residual_conjugate]
  constructor
  · intro h
    have back := congrArg (fun x => (↑T⁻¹ : Matrix ι ι R) *ᵥ x) h
    simpa only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] using back
  · intro h
    rw [h, Matrix.mulVec_zero]

theorem readout_conjugate {κ : Type*} (T : (Matrix ι ι R)ˣ) (C : Matrix κ ι R) (z : ι → R) :
    (C * (↑T⁻¹ : Matrix ι ι R)) *ᵥ (T.val *ᵥ z) = C *ᵥ z := by
  rw [mulVec_mulVec, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

def diagonalGauge (phase : ι → Rˣ) : (Matrix ι ι R)ˣ where
  val := diagonal fun i => (phase i).val
  inv := diagonal fun i => ↑(phase i)⁻¹
  val_inv := by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; funext i; exact Units.mul_inv _
  inv_val := by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; funext i; exact Units.inv_mul _

/-- A particular walk records the intermediate vertices, independently
of whether the selected matrix entries vanish. -/
inductive StateWalk (ι : Type*) : ι → ι → Type _
  | nil (i : ι) : StateWalk ι i i
  | cons {j k : ι} (i : ι) : StateWalk ι j k → StateWalk ι i k

def StateWalk.amplitude (A : Matrix ι ι R) : {j i : ι} → StateWalk ι j i → R
  | _, _, .nil _ => 1
  | _, _, .cons i (j := j) p => p.amplitude A * A j i

theorem StateWalk.amplitude_gauge (phase : ι → Rˣ) (A : Matrix ι ι R)
    {j i : ι} (p : StateWalk ι j i) :
    p.amplitude (conjugate (diagonalGauge phase) A) =
      (phase i).val * p.amplitude A * (↑(phase j)⁻¹ : R) := by
  induction p with
  | nil v => simp [StateWalk.amplitude]
  | @cons j k i p ih =>
    have edge : conjugate (diagonalGauge phase) A j i =
        (phase j).val * A j i * (↑(phase i)⁻¹ : R) := by
      change ((diagonal (fun v => (phase v).val) * A) *
        diagonal (fun v => (↑(phase v)⁻¹ : R))) j i = _
      rw [mul_diagonal, diagonal_mul]
    rw [StateWalk.amplitude, StateWalk.amplitude, ih, edge]
    calc
      _ = (phase k).val * p.amplitude A * A j i *
          ((↑(phase j)⁻¹ : R) * (phase j).val) * (↑(phase i)⁻¹ : R) := by ring
      _ = _ := by rw [Units.inv_mul, mul_one, mul_assoc ((phase k).val)]

theorem pathWeight_diagonalGauge (phase : ι → Rˣ) (A : Matrix ι ι R) (n : Nat) (i j : ι) :
    pathWeight (conjugate (diagonalGauge phase) A) n i j =
      (phase i).val * pathWeight A n i j * (↑(phase j)⁻¹ : R) := by
  rw [pathWeight_eq_pow, pathWeight_eq_pow, conjugate_pow, conjugate]
  change ((diagonal (fun i => (phase i).val) * A ^ n) *
    diagonal (fun i => (↑(phase i)⁻¹ : R))) i j = _
  rw [mul_diagonal, diagonal_mul]

theorem pathWeight_fixed_frame (phase : ι → Rˣ) (A : Matrix ι ι R) (n : Nat) (i j : ι)
    (hi : phase i = 1) (hj : phase j = 1) :
    pathWeight (conjugate (diagonalGauge phase) A) n i j = pathWeight A n i j := by
  rw [pathWeight_diagonalGauge, hi, hj]
  simp

end Incidence.AffineFeedback
