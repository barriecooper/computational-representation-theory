module

public import CRT.Algebraic.Deformation.FinalProduct
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Input translations witnessed by actual affine coefficient directions -/

@[expose] public section

namespace Incidence.ProductWitnessTangent
open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
noncomputable section
variable {r n : ℕ} {ι : Type} (j : Fin r)

def shiftForm (f : AffineForm r n) : AffineForm r n :=
  f (inputSlot n j) • AffineForm.select (constantSlot r n)

theorem shift_form (f : AffineForm r n) (v : Fin n → Polynomials r) :
    formVariation f (shiftForm j f) v (fun i => pderiv j (v i)) = pderiv j (f.eval v) := by
  have e (i) : pderiv j (basis v i) =
      (if i = inputSlot n j then 1 else 0) + tangentBasis (fun i => pderiv j (v i)) i := by
    refine Fin.addCases (fun k => ?_) (Fin.addCases (fun k => ?_) (fun k => ?_)) i
    · simp [basis,tangentBasis,inputSlot]
      have ne : Fin.castAdd (r+n) k ≠ Fin.natAdd 1 (Fin.castAdd n j) := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [ne]
    · by_cases h : k = j
      · subst k; simp [basis,tangentBasis,inputSlot]
      simp [basis,tangentBasis,inputSlot,h,pderiv_X_of_ne h]
    simp [basis,tangentBasis,inputSlot]
    intro h; have := congrArg Fin.val h; simp at this; omega
  have c : (shiftForm j f).eval v = f (inputSlot n j) • (1 : Polynomials r) := by
    have h (a : ℂ) (g : AffineForm r n) : (a • g).eval v = a • g.eval v := by
      simp [AffineForm.eval,smul_smul,Finset.smul_sum,Pi.smul_apply]
    rw [shiftForm,h,AffineForm.eval_select]
    simp [basis,constantSlot]
  rw [formVariation,c,AffineForm.eval,map_sum]
  have lin (a : ℂ) (x : Polynomials r) : pderiv j (a • x) = a • pderiv j x :=
    (pderiv j).toLinearMap.map_smul _ _
  simp_rw [lin,e,smul_add,Finset.sum_add_distrib]
  simp [smul_ite]

def shiftStages : {n : ℕ} → Program r n → StageForms r n ℂ
  | _, .empty => fun i => i.elim0
  | _, .push p l h => Fin.lastCases (shiftForm j l,shiftForm j h) (shiftStages p)

theorem shift_register (p : Program r n) :
    registerDerivative p (shiftStages j p) = fun i => pderiv j (p.registers i) := by
  induction p with
  | empty => funext i; exact i.elim0
  | @push t p l h ih =>
    have e : (shiftStages j (p.push l h)).prefix = shiftStages j p := by
      funext i
      simp only [StageForms.prefix,shiftStages,Fin.lastCases_castSucc]
    rw [registerDerivative_push,e,ih]
    simp only [shiftStages,Fin.lastCases_last,shift_form]
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [Program.registers,add_comm,mul_comm]
    simp [Program.registers]

def translation (p : TupleProgram r n ι) : Direction r n ι :=
  (shiftStages j p.program,fun i => shiftForm j (p.readout i))

theorem translate (p : TupleProgram r n ι) :
    J p (translation j p) = fun i => pderiv j (p.output i) := by
  funext i
  rw [J_apply,translation,shift_register,shift_form]
  rfl

theorem readout_mem (p : TupleProgram r n ι) (u : ι → Polynomials r)
    (h : ∀ i, u i ∈ p.program.span) : u ∈ (J p).range := by
  choose f hf using fun i => (p.program.mem_span_iff _).mp (h i)
  refine ⟨(0,f),?_⟩
  funext i
  rw [J_apply]
  have zero (k : Fin (1+(r+n))) : tangentBasis (0 : Fin n → Polynomials r) k = 0 := by
    refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (fun _ => ?_)) k <;>
      simp [tangentBasis]
  simp only [formVariation,map_zero,zero,smul_zero,Finset.sum_const_zero,add_zero]
  exact hf i

end
end Incidence.ProductWitnessTangent
