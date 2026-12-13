module

public import CRT.Algebraic.Deformation.Lifting.SharpSequential

@[expose] public section

namespace Incidence.BilinearTensor

open MvPolynomial MELMultivariateArithmetic ProductWitnessTangent MELMultivariateFiltration ProjectiveProductPrograms
open scoped Matrix
noncomputable section

def slopeForm (f : Polynomials r) (s : ℕ) : AffineForm r s :=
  Fin.addCases (fun _ => 0) (Fin.addCases (linearPart f) (fun _ => 0))

theorem slopeForm_eval (f : Polynomials r) (v : Fin s → Polynomials r) :
    (slopeForm f s).eval v = homogeneousComponent 1 f := by
  rw [AffineForm.eval]
  simp [slopeForm,basis,Fin.sum_univ_add,smul_eq_C_mul]
  induction f using MvPolynomial.induction_on' with
  | add a b ha hb =>
    simp only [linearPart,map_add,add_mul,Finset.sum_add_distrib] at ha hb ⊢
    rw [ha,hb]
  | monomial d c =>
    unfold linearPart
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)]
    split_ifs with hd
    · obtain ⟨j,rfl⟩ := (Finsupp.sum_eq_one_iff d).mp hd.symm
      rw [← C_mul_X_eq_monomial]
      simp [Pi.single_apply,apply_ite C,ite_mul]
    · simp

def slopeProgram : {t : ℕ} → (Fin t → Polynomials r) → (Fin t → Polynomials r) → Program r t
  | 0,_,_ => .empty
  | t+1,f,g => (slopeProgram (f ∘ Fin.succ) (g ∘ Fin.succ)).push
      (slopeForm (f 0) t) (slopeForm (g 0) t)

theorem slope_register (f g : Fin t → Polynomials r) (j : Fin t) :
    (slopeProgram f g).registers j = homogeneousComponent 1 (f j) * homogeneousComponent 1 (g j) := by
  induction t with
  | zero => exact j.elim0
  | succ t ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [slopeProgram,Program.registers,slopeForm_eval]
    · exact ih (f ∘ Fin.succ) (g ∘ Fin.succ) k

theorem slope_parallel (f g : Fin t → Polynomials r) : ParallelOperands (slopeProgram f g) := by
  induction t with
  | zero => trivial
  | succ t ih =>
    exact ⟨ih _ _,fun j => by simp [slopeForm,registerSlot]⟩

private theorem slope_bound (f : Polynomials r) (t : ℕ) (R : ℝ) (hr : 0 ≤ R)
    (hf : ∀ i, ‖linearPart f i‖ ≤ R) (k : Fin (1+(r+t))) : ‖slopeForm f t k‖ ≤ R := by
  refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (fun _ => ?_)) k
  all_goals simp only [slopeForm,Fin.addCases_left,Fin.addCases_right,norm_zero]
  all_goals first | exact hr | exact hf _

theorem slope_slots (f g : Fin t → Polynomials r) (R : ℝ) (hr : 0 ≤ R)
    (hf : ∀ j i, ‖linearPart (f j) i‖ ≤ R) (hg : ∀ j i, ‖linearPart (g j) i‖ ≤ R) :
    SlotsBounded (slopeProgram f g) R := by
  induction t with
  | zero => exact fun i => i.elim0
  | succ t ih =>
    intro j
    refine Fin.lastCases ?_ (fun i k => ?_) j
    · intro k
      simp only [slopeProgram,operands,Fin.lastCases_last]
      exact ⟨slope_bound _ _ _ hr (hf 0) k,slope_bound _ _ _ hr (hg 0) k⟩
    · simp only [slopeProgram,operands,Fin.lastCases_castSucc]
      exact ih (f ∘ Fin.succ) (g ∘ Fin.succ) (fun j => hf j.succ) (fun j => hg j.succ) i k

/-- Compile homogeneous products of the two input slopes and the specified
inverse row matrix. Bounds concern every complex slot before rounding. -/
theorem compile_quadratic (p : TupleProgram r t (Fin t)) (f g : Fin t → Polynomials r)
    (A : Matrix (Fin t) (Fin t) ℂ) (ha : IsUnit A.det)
    (he : ∀ j, part p 2 (A j) = homogeneousComponent 1 (f j) * homogeneousComponent 1 (g j))
    (R : ℝ) (hr : 0 ≤ R) (hf : ∀ j i, ‖linearPart (f j) i‖ ≤ R)
    (hg : ∀ j i, ‖linearPart (g j) i‖ ≤ R) (hw : ∀ i j, ‖A⁻¹ i j‖ ≤ R) :
    ∃ q : TupleProgram r t (Fin t), IsParallel q ∧ (∀ s, ‖slotValue q s‖ ≤ R) ∧
      ∀ i, q.output i = homogeneousComponent 2 (p.output i) := by
  let q : TupleProgram r t (Fin t) := ⟨slopeProgram f g,fun i => linearReadout (A⁻¹ i)⟩
  refine ⟨q,slope_parallel f g,?_,?_⟩
  · rintro (⟨j,b,k⟩ | ⟨i,k⟩)
    · cases b
      · exact (slope_slots f g R hr hf hg j k).1
      · exact (slope_slots f g R hr hf hg j k).2
    · change ‖linearReadout (A⁻¹ i) k‖ ≤ _
      refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (fun j => ?_)) k
      · simpa [linearReadout] using hr
      · simpa [linearReadout] using hr
      · simpa [linearReadout] using hw i j
  · intro i
    change (linearReadout (A⁻¹ i)).eval (slopeProgram f g).registers = _
    rw [linearReadout_eval]
    simp only [slope_register,← he,← smul_eq_C_mul]
    change combination (A⁻¹ i) (fun j => combination (A j)
      (fun k => homogeneousComponent 2 (p.output k))) = _
    rw [comb_change,raw_row _ ha]
    simp [combination,Pi.single_apply,ite_smul]

theorem quadratic_error {p q : TupleProgram (n+n) n (Fin n)}
    (he : ∀ i, q.output i = homogeneousComponent 2 (p.output i)) : err q ≤ err p := by
  apply (dist_pi_le_iff (show 0 ≤ err p from dist_nonneg)).mpr
  rintro ⟨i,e⟩
  have hp := (dist_pi_le_iff (show 0 ≤ err p from dist_nonneg)).mp
    (show dist (encodeTensor n (truncatedTensor n)) (coordinates p) ≤ err p from le_rfl) (i,e)
  change dist ((truncatedOutput n i).coeff (boxExponent e))
    ((q.output i).coeff (boxExponent e)) ≤ _
  rw [he,coeff_homogeneousComponent]
  split
  · exact hp
  · rw [← homogeneousComponent_eq_self (truncatedOutput_homogeneous n i),coeff_homogeneousComponent,
      ite_eq_right (by assumption),dist_self]
    exact dist_nonneg

end
end Incidence.BilinearTensor
