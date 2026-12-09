module

public import CRT.Transformations.PresentationContraction
public import CRT.Algebraic.Deformation.SlotForms
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

namespace Incidence.ProductWitnessQuiver

open MvPolynomial Matrix
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms ProductWitnessTangent
open scoped BigOperators

/-- The stage at chronological index `i` is stored at index `i.rev`. -/
def chronological {V : Type*} (v : Fin t → V) : Fin t → V := fun i => v i.rev

@[simp] theorem chronological_twice (v : Fin t → V) : chronological (chronological v) = v := by
  funext i
  simp [chronological]

@[simp] theorem chronological_cons_last (v : Fin t → V) (a : V) :
    chronological (Fin.cons a v) (Fin.last t) = a := by
  simp [chronological]

@[simp] theorem chronological_cons_castSucc (v : Fin t → V) (a : V) (i : Fin t) :
    chronological (Fin.cons a v) i.castSucc = chronological v i := by
  simp [chronological, Fin.rev_castSucc]

/-- Both operand forms may contribute to the same register arrow. The index
in this local formula is a stored (newest-first) index in the prefix. -/
noncomputable def arrowWeight (p : Program r t) (l h : AffineForm r t) (j : Fin t) :
    Polynomials r :=
  C (l (registerSlot j)) * h.eval p.registers + C (h (registerSlot j)) * l.eval p.registers

/-- Row `i`, column `j` is propagation from chronological register `j`
to chronological register `i`. -/
noncomputable def propagation : Program r t → Matrix (Fin t) (Fin t) (Polynomials r)
  | .empty => 0
  | .push p l h => Matrix.of (fun i =>
      Fin.lastCases (Fin.lastCases 0 (fun j => arrowWeight p l h j.rev))
        (fun i => Fin.lastCases 0 (fun j => propagation p i j)) i)

@[simp] theorem propagation_last_last (p : Program r t) (l h : AffineForm r t) :
    propagation (p.push l h) (Fin.last t) (Fin.last t) = 0 := by
  simp [propagation]

@[simp] theorem propagation_last_castSucc (p : Program r t) (l h : AffineForm r t) (j : Fin t) :
    propagation (p.push l h) (Fin.last t) j.castSucc = arrowWeight p l h j.rev := by
  simp [propagation]

@[simp] theorem propagation_castSucc_last (p : Program r t) (l h : AffineForm r t) (i : Fin t) :
    propagation (p.push l h) i.castSucc (Fin.last t) = 0 := by
  simp [propagation]

@[simp] theorem propagation_castSucc_castSucc (p : Program r t) (l h : AffineForm r t) (i j : Fin t) :
    propagation (p.push l h) i.castSucc j.castSucc = propagation p i j := by
  simp [propagation]

theorem propagation_zero_of_le (p : Program r t) (i j : Fin t) (h : i ≤ j) :
    propagation p i j = 0 := by
  induction p with
  | empty => exact i.elim0
  | @push n p l g ih =>
    revert h
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases (fun _ => propagation_last_last p l g) (fun j h => ?_) j
      exact (not_le_of_gt (Fin.castSucc_lt_last j) h).elim
    · refine Fin.lastCases (fun _ => propagation_castSucc_last p l g i) (fun j h => ?_) j
      rw [propagation_castSucc_castSucc]
      exact ih i j (Fin.castSucc_le_castSucc_iff.mp h)

/-- A permitted chronological register arrow. Its representation may be zero. -/
abbrev RegisterArrow (t : ℕ) := { ij : Fin t × Fin t // ij.2 < ij.1 }

/-- Each register carries one copy of the polynomial ring. The ordered pair
records the consumer followed by the source. -/
noncomputable def arrowLinear (p : Program r t) (e : RegisterArrow t) :
    Polynomials r →ₗ[Polynomials r] Polynomials r :=
  (LinearMap.id : Polynomials r →ₗ[Polynomials r] Polynomials r).smulRight
    (propagation p e.val.1 e.val.2)

theorem arrowLinear_apply (p : Program r t) (e : RegisterArrow t) (v : Polynomials r) :
    arrowLinear p e v = propagation p e.val.1 e.val.2 * v := by
  simp [arrowLinear, mul_comm]

/-- A form evaluated on the baseline values, linear only in its scalar slots. -/
noncomputable def slotEvaluation (v : Fin t → Polynomials r) :
    AffineForm r t →ₗ[ℂ] Polynomials r :=
  ∑ i, (LinearMap.proj i).smulRight (basis v i)

@[simp] theorem slotEvaluation_apply (v : Fin t → Polynomials r) (f : AffineForm r t) :
    slotEvaluation v f = f.eval v := by
  simp [slotEvaluation, AffineForm.eval]

/-- Inhomogeneous injection from the two local operand forms. -/
noncomputable def localInjection (p : Program r t) (l h : AffineForm r t) :
    AffineForm r t × AffineForm r t →ₗ[ℂ] Polynomials r :=
  ((rightMul (h.eval p.registers)).comp (slotEvaluation p.registers)).coprod
    ((rightMul (l.eval p.registers)).comp (slotEvaluation p.registers))

@[simp] theorem localInjection_apply (p : Program r t) (l h dl dh : AffineForm r t) :
    localInjection p l h (dl, dh) = dl.eval p.registers * h.eval p.registers +
      dh.eval p.registers * l.eval p.registers := by
  simp [localInjection, rightMul]

/-- Direct coefficient injections, in chronological stage order. -/
noncomputable def injection : (p : Program r t) → StageForms r t ℂ →ₗ[ℂ] (Fin t → Polynomials r)
  | .empty => 0
  | .push p l h => LinearMap.pi (Fin.lastCases
      ((localInjection p l h).comp (LinearMap.proj (Fin.last _)))
      (fun j => (LinearMap.proj j).comp ((injection p).comp prefixMap)))

@[simp] theorem injection_last (p : Program r t) (l h : AffineForm r t) (d : StageForms r (t + 1) ℂ) :
    injection (p.push l h) d (Fin.last t) = localInjection p l h (d (Fin.last t)) := by
  simp [injection]

@[simp] theorem injection_castSucc (p : Program r t) (l h : AffineForm r t)
    (d : StageForms r (t + 1) ℂ) (j : Fin t) :
    injection (p.push l h) d j.castSucc = injection p d.prefix j := by
  simp [injection, prefixMap]
  rfl

noncomputable def readoutPropagation (p : TupleProgram r t ι) : Matrix ι (Fin t) (Polynomials r) :=
  Matrix.of fun i j => C (p.readout i (registerSlot j.rev))

noncomputable def readoutInjection (p : TupleProgram r t ι) :
    (ι → AffineForm r t) →ₗ[ℂ] (ι → Polynomials r) :=
  LinearMap.pi fun i => (slotEvaluation p.program.registers).comp (LinearMap.proj i)

@[simp] theorem readoutInjection_apply (p : TupleProgram r t ι) (d : ι → AffineForm r t) (i : ι) :
    readoutInjection p d i = (d i).eval p.program.registers := by
  simp [readoutInjection]

private theorem formVariation_slots (f df : AffineForm r t) (v dv : Fin t → Polynomials r) :
    formVariation f df v dv = df.eval v + ∑ j, C (f (registerSlot j)) * dv j := by
  simp [formVariation, tangentBasis, Fin.sum_univ_add, registerSlot, smul_eq_C_mul]

private theorem reversed_sum {V : Type*} [AddCommMonoid V] (f : Fin t → V) :
    (∑ j : Fin t, f j.rev) = ∑ j, f j :=
  Equiv.sum_comp Fin.revPerm f

/-- The accepted actual derivative satisfies the inhomogeneous register equation. -/
theorem register_equation (p : Program r t) (d : StageForms r t ℂ) :
    chronological (registerDerivative p d) =
      propagation p *ᵥ chronological (registerDerivative p d) + injection p d := by
  induction p with
  | empty => funext i; exact i.elim0
  | @push n p l h ih =>
    rw [registerDerivative_push]
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Pi.add_apply, chronological_cons_last, injection_last]
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      simp only [propagation_last_castSucc, chronological_cons_castSucc, propagation_last_last, zero_mul, add_zero]
      have hsum :
          (∑ j : Fin n, arrowWeight p l h j.rev * chronological (registerDerivative p d.prefix) j) =
            (∑ j, C (l (registerSlot j)) * registerDerivative p d.prefix j) * h.eval p.registers +
            (∑ j, C (h (registerSlot j)) * registerDerivative p d.prefix j) * l.eval p.registers := by
        unfold chronological
        rw [reversed_sum (fun j => arrowWeight p l h j * registerDerivative p d.prefix j),
          Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        unfold arrowWeight
        ring
      rw [hsum, formVariation_slots, formVariation_slots]
      change _ = _ + localInjection p l h ((d (Fin.last n)).1, (d (Fin.last n)).2)
      rw [localInjection_apply]
      simp only [add_mul]
      abel
    · simp only [Pi.add_apply, chronological_cons_castSucc, injection_castSucc]
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      simp only [propagation_castSucc_castSucc, propagation_castSucc_last, chronological_cons_castSucc,
        zero_mul, add_zero]
      exact congrFun (ih d.prefix) i

/-- The accepted actual readout derivative is the register response plus the
direct readout-coefficient injection. -/
theorem readout_equation (p : TupleProgram r t ι) (d : Direction r t ι) :
    J p d = readoutPropagation p *ᵥ chronological (registerDerivative p.program d.1) +
      readoutInjection p d.2 := by
  funext i
  rw [J_apply, formVariation_slots]
  change _ = (∑ j : Fin t, C (p.readout i (registerSlot j.rev)) *
    registerDerivative p.program d.1 j.rev) + _
  rw [reversed_sum (fun j => C (p.readout i (registerSlot j)) * registerDerivative p.program d.1 j),
    readoutInjection_apply, add_comm]

/-- A length-`k` walk must advance at least `k` chronological places. -/
theorem pow_zero_of_gap {S : Type*} [Semiring S] (A : Matrix (Fin t) (Fin t) S)
    (ha : ∀ i j, i ≤ j → A i j = 0) (k : ℕ) (i j : Fin t)
    (h : i.val < j.val + k) : (A ^ k) i j = 0 := by
  induction k generalizing i j with
  | zero =>
    have hn : i ≠ j := fun e => (Nat.ne_of_lt (by simpa using h)) (congrArg Fin.val e)
    rw [pow_zero, Matrix.one_apply, ite_eq_right hn]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hu : u ≤ j
    · rw [ha u j hu, mul_zero]
    · have hju : j.val < u.val := lt_of_not_ge hu
      rw [ih i u (by omega), zero_mul]

theorem propagation_pow_eq_zero (p : Program r t) : propagation p ^ t = 0 := by
  apply Matrix.ext
  intro i j
  exact pow_zero_of_gap (propagation p) (propagation_zero_of_le p) t i j (by omega)

/-- Matrix coefficients of the finite path transfer, including length zero. -/
def pathSum {S : Type*} [Semiring S] (A : Matrix (Fin t) (Fin t) S) :
    Matrix (Fin t) (Fin t) S :=
  ∑ k ∈ Finset.range t, A ^ k

noncomputable def transfer (p : Program r t) : Matrix (Fin t) (Fin t) (Polynomials r) :=
  pathSum (propagation p)

theorem transfer_mul_state (p : Program r t) : transfer p * (1 - propagation p) = 1 := by
  rw [transfer, pathSum, geom_sum_mul_neg, propagation_pow_eq_zero, sub_zero]

theorem state_mul_transfer (p : Program r t) : (1 - propagation p) * transfer p = 1 := by
  rw [transfer, pathSum, mul_neg_geom_sum, propagation_pow_eq_zero, sub_zero]

/-- The register state residual alone contracts to the empty complex.
The injection and readout maps are needed for the coefficient response. -/
noncomputable def stateContraction (p : Program r t) :
    PresentationContraction.Contraction (1 - propagation p)
      (0 : Matrix (Fin 0) (Fin 0) (Polynomials r)) where
  p₀ := 0
  i₀ := 0
  p₁ := 0
  i₁ := 0
  h := transfer p
  p_chain := by simp
  i_chain := by simp
  split₀ := by apply Matrix.ext; intro i; exact i.elim0
  split₁ := by apply Matrix.ext; intro i; exact i.elim0
  hom₀ := by simp [transfer_mul_state]
  hom₁ := by simp [state_mul_transfer]

theorem state_solution_iff (p : Program r t) (z b : Fin t → Polynomials r) :
    z = propagation p *ᵥ z + b ↔ z = transfer p *ᵥ b := by
  have h : (1 - propagation p) *ᵥ z = z - propagation p *ᵥ z := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  constructor
  · intro hz
    have hb : (1 - propagation p) *ᵥ z = b := by
      rw [h, sub_eq_iff_eq_add, add_comm]
      exact hz
    rw [← hb, Matrix.mulVec_mulVec, transfer_mul_state, Matrix.one_mulVec]
  · intro hz
    have hb : (1 - propagation p) *ᵥ z = b := by
      rw [hz, Matrix.mulVec_mulVec, state_mul_transfer, Matrix.one_mulVec]
    rwa [h, sub_eq_iff_eq_add, add_comm] at hb

theorem register_transfer (p : Program r t) (d : StageForms r t ℂ) :
    chronological (registerDerivative p d) = transfer p *ᵥ injection p d :=
  (state_solution_iff p _ _).mp (register_equation p d)

theorem readout_transfer (p : TupleProgram r t ι) (d : Direction r t ι) :
    J p d = readoutPropagation p *ᵥ (transfer p.program *ᵥ injection p.program d.1) +
      readoutInjection p d.2 := by
  rw [readout_equation, register_transfer]

/-- The transfer formula as an equality of complex-linear coefficient maps.
The two intermediate matrix actions are linear over the polynomial ring. -/
theorem J_eq_transfer (p : TupleProgram r t ι) :
    J p =
      ((readoutPropagation p).mulVecLin.restrictScalars ℂ).comp
        (((transfer p.program).mulVecLin.restrictScalars ℂ).comp
          ((injection p.program).comp (LinearMap.fst ℂ _ _))) +
        (readoutInjection p).comp (LinearMap.snd ℂ _ _) := by
  apply LinearMap.ext
  exact readout_transfer p

theorem obstruction_zero_iff_transfer (p : TupleProgram r t ι) (v : ι → Polynomials r) :
    obstruction p v = 0 ↔ ∃ d : Direction r t ι,
      readoutPropagation p *ᵥ (transfer p.program *ᵥ injection p.program d.1) +
        readoutInjection p d.2 = v := by
  change Submodule.Quotient.mk v = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  simp_rw [readout_transfer]

/-- Weighted paths counted by their last chronological arrow. An empty
path has weight one precisely when its endpoints agree. -/
def pathWeight {S : Type*} [Semiring S] (A : Matrix (Fin t) (Fin t) S) :
    ℕ → Fin t → Fin t → S
  | 0 => fun i j => if i = j then 1 else 0
  | k + 1 => fun i j => ∑ u ∈ Finset.univ.filter (· < i), A i u * pathWeight A k u j

theorem pathWeight_eq_pow {S : Type*} [Semiring S] (A : Matrix (Fin t) (Fin t) S)
    (ha : ∀ i j, i ≤ j → A i j = 0) (k : ℕ) (i j : Fin t) :
    pathWeight A k i j = (A ^ k) i j := by
  induction k generalizing i j with
  | zero => rw [pathWeight, pow_zero, Matrix.one_apply]
  | succ k ih =>
    rw [pathWeight, pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro u hu h
    rw [ha i u (le_of_not_gt (fun hlt => h (Finset.mem_filter.mpr ⟨hu, hlt⟩))), zero_mul]

theorem map_transfer {S : Type*} [Semiring S] (φ : Polynomials r →+* S) (p : Program r t) :
    (transfer p).map φ = pathSum ((propagation p).map φ) := by
  change φ.mapMatrix (pathSum (propagation p)) = _
  unfold pathSum
  rw [map_sum]
  simp only [map_pow]
  rfl

/-- Componentwise evaluation of polynomial tuples at a numerical input. -/
noncomputable def evaluateTuple (x : Fin r → ℂ) : (ι → Polynomials r) →ₗ[ℂ] (ι → ℂ) :=
  LinearMap.pi fun i => (aeval x).toLinearMap.comp (LinearMap.proj i)

@[simp] theorem evaluateTuple_apply (x : Fin r → ℂ) (v : ι → Polynomials r) (i : ι) :
    evaluateTuple x v i = aeval x (v i) := rfl

noncomputable def numericalResponse (x : Fin r → ℂ) (p : TupleProgram r t ι) :
    Direction r t ι →ₗ[ℂ] (ι → ℂ) :=
  (evaluateTuple x).comp (J p)

theorem numerical_arrowWeight (x : Fin r → ℂ) (p : Program r t) (l h : AffineForm r t)
    (j : Fin t) :
    aeval x (arrowWeight p l h j) =
      l (registerSlot j) * aeval x (h.eval p.registers) +
        h (registerSlot j) * aeval x (l.eval p.registers) := by
  simp [arrowWeight]

theorem numerical_localInjection (x : Fin r → ℂ) (p : Program r t)
    (l h dl dh : AffineForm r t) :
    aeval x (localInjection p l h (dl, dh)) =
      aeval x (dl.eval p.registers) * aeval x (h.eval p.registers) +
        aeval x (dh.eval p.registers) * aeval x (l.eval p.registers) := by
  simp

/-- Point evaluation commutes with propagation, finite path transfer, and
both local coefficient injections. -/
theorem numericalResponse_transfer (x : Fin r → ℂ) (p : TupleProgram r t ι) (d : Direction r t ι) :
    numericalResponse x p d =
      (readoutPropagation p).map (aeval x) *ᵥ
        (pathSum ((propagation p.program).map (aeval x)) *ᵥ evaluateTuple x (injection p.program d.1)) +
        evaluateTuple x (readoutInjection p d.2) := by
  funext i
  change aeval x (J p d i) = _
  have h := congrFun (readout_transfer p d) i
  let φ : Polynomials r →+* ℂ := (aeval x).toRingHom
  change φ (J p d i) = _
  have hv : (φ ∘ (transfer p.program *ᵥ injection p.program d.1)) =
      (transfer p.program).map φ *ᵥ (φ ∘ injection p.program d.1) :=
    funext fun j => φ.map_mulVec _ _ j
  rw [h, Pi.add_apply, map_add, RingHom.map_mulVec, hv, map_transfer]
  rfl

end Incidence.ProductWitnessQuiver
