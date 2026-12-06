module

public import Incidence.ProductWitnessTangent
public import Incidence.FilteredProductSpans
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial TrivSqZeroExt
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open scoped BigOperators

def inputSlot (t : ℕ) (i : Fin r) : Fin (1 + (r + t)) :=
  Fin.natAdd 1 (Fin.castAdd t i)

def registerSlot (j : Fin t) : Fin (1 + (r + t)) :=
  Fin.natAdd 1 (Fin.natAdd r j)

def inputForm (t : ℕ) (i : Fin r) : AffineForm r t := AffineForm.select (inputSlot t i)
def registerForm (j : Fin t) : AffineForm r t := AffineForm.select (registerSlot (r := r) j)

@[simp] theorem eval_inputForm (i : Fin r) (v : Fin t → Polynomials r) :
    (inputForm t i).eval v = X i := by
  rw [inputForm, AffineForm.eval_select, inputSlot, basis, Fin.addCases_right, Fin.addCases_left]

@[simp] theorem eval_registerForm (j : Fin t) (v : Fin t → Polynomials r) :
    (registerForm (r := r) j).eval v = v j := by
  rw [registerForm, AffineForm.eval_select, registerSlot, basis, Fin.addCases_right, Fin.addCases_right]

@[simp] theorem eval_add_form (f g : AffineForm r t) (v : Fin t → Polynomials r) :
    (f + g).eval v = f.eval v + g.eval v := by
  simp only [AffineForm.eval, Pi.add_apply, add_smul, Finset.sum_add_distrib]

@[simp] theorem eval_sub_form (f g : AffineForm r t) (v : Fin t → Polynomials r) :
    (f - g).eval v = f.eval v - g.eval v := by
  simp only [AffineForm.eval, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

@[simp] theorem eval_zero_form (v : Fin t → Polynomials r) : (0 : AffineForm r t).eval v = 0 := by
  simp [AffineForm.eval]

theorem formVariation_select (i : Fin (1 + (r + t))) (df : AffineForm r t)
    (v dv : Fin t → Polynomials r) :
    formVariation (AffineForm.select i) df v dv = df.eval v + tangentBasis dv i := by
  classical
  unfold formVariation AffineForm.select
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

@[simp] theorem formVariation_register (j : Fin t) (df : AffineForm r t) (v dv : Fin t → Polynomials r) :
    formVariation (registerForm (r := r) j) df v dv = df.eval v + dv j := by
  rw [registerForm, formVariation_select, registerSlot, tangentBasis,
    Fin.addCases_right, Fin.addCases_right]

@[simp] theorem formVariation_input (i : Fin r) (df : AffineForm r t) (v dv : Fin t → Polynomials r) :
    formVariation (inputForm t i) df v dv = df.eval v := by
  rw [inputForm, formVariation_select, inputSlot, tangentBasis,
    Fin.addCases_right, Fin.addCases_left, add_zero]

@[simp] theorem formVariation_at_empty (f df : AffineForm r 0) :
    formVariation f df (Program.empty : Program r 0).registers
      (fun i => (i : Fin 0).elim0) = df.eval Program.empty.registers := by
  rw [formVariation]
  have h (i : Fin (1 + (r + 0))) :
      tangentBasis (r := r) (fun j : Fin 0 => j.elim0) i = 0 := by
    refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (fun j => j.elim0)) i
    · rw [tangentBasis, Fin.addCases_left]
    · rw [tangentBasis, Fin.addCases_right, Fin.addCases_left]
  simp [h]

theorem firstRegisterDerivative (l h : AffineForm r 0) (d : StageForms r 1 ℂ) :
    registerDerivative (Program.empty.push l h) d 0 =
      AffineForm.eval (d 0).1 Program.empty.registers * h.eval Program.empty.registers +
      AffineForm.eval (d 0).2 Program.empty.registers * l.eval Program.empty.registers := by
  rw [registerDerivative_push, Fin.cons_zero]
  have he : registerDerivative (Program.empty : Program r 0) d.prefix =
      fun i : Fin 0 => i.elim0 := by funext i; exact i.elim0
  rw [he, formVariation_at_empty, formVariation_at_empty]
  rfl

def stageDirection (l h : AffineForm r 0) : StageForms r 1 ℂ :=
  Fin.lastCases (l, h) (fun i => i.elim0)

@[simp] theorem stageDirection_zero (l h : AffineForm r 0) :
    stageDirection l h 0 = (l, h) :=
  Fin.lastCases_last ..

noncomputable def singleProduct (l h : AffineForm 2 0) : TupleProgram 2 1 Unit :=
  ⟨Program.empty.push l h, fun _ => registerForm 0⟩

noncomputable def zeroZero : TupleProgram 2 1 Unit := singleProduct 0 0
noncomputable def xZero : TupleProgram 2 1 Unit := singleProduct (inputForm 0 0) 0

theorem singleProduct_J (l h : AffineForm 2 0) (d : Direction 2 1 Unit) :
    J (singleProduct l h) d () =
      (Program.empty.push l h).output (d.2 ()) +
        (AffineForm.eval (d.1 0).1 Program.empty.registers * h.eval Program.empty.registers +
          AffineForm.eval (d.1 0).2 Program.empty.registers * l.eval Program.empty.registers) := by
  rw [J_apply]
  change formVariation (registerForm 0) (d.2 ()) (Program.empty.push l h).registers
    (registerDerivative (Program.empty.push l h) d.1) = _
  rw [formVariation_register, firstRegisterDerivative]
  rfl

theorem zero_examples_same_output : zeroZero.output = 0 ∧ xZero.output = 0 := by
  constructor <;> funext i <;>
    simp [zeroZero, xZero, singleProduct, TupleProgram.output, Program.output, Program.registers]

theorem zero_examples_same_span :
    zeroZero.program.span = (Program.empty : Program 2 0).span ∧
      xZero.program.span = (Program.empty : Program 2 0).span := by
  refine ⟨(FilteredProductSpans.zero_push_same_span Program.empty).1, ?_⟩
  change ((Program.empty : Program 2 0).push (inputForm 0 0) 0).span = Program.empty.span
  apply le_antisymm _ (Program.span_push _ _ _)
  apply span_push_le _ _ _ _ le_rfl
  simp [Program.output]

noncomputable abbrev AffinePlane := (Program.empty : Program 2 0).span

theorem zeroZero_image (v : Polynomials 2) :
    (fun _ : Unit => v) ∈ LinearMap.range (J zeroZero) ↔ v ∈ AffinePlane := by
  constructor
  · rintro ⟨d, hd⟩
    have he := congrFun hd ()
    change J (singleProduct 0 0) d () = v at he
    rw [singleProduct_J] at he
    simp only [eval_zero_form, mul_zero, add_zero] at he
    change v ∈ (Program.empty : Program 2 0).span
    rw [← he, ← zero_examples_same_span.1]
    exact (zeroZero.program.mem_span_iff _).mpr ⟨d.2 (), rfl⟩
  · intro hv
    change v ∈ (Program.empty : Program 2 0).span at hv
    rw [← zero_examples_same_span.1] at hv
    obtain ⟨g, hg⟩ := (zeroZero.program.mem_span_iff _).mp hv
    refine ⟨⟨0, fun _ => g⟩, funext fun i => ?_⟩
    cases i
    change J (singleProduct 0 0) _ () = v
    rw [singleProduct_J]
    simpa [zeroZero, singleProduct] using hg

theorem xZero_image (v : Polynomials 2) :
    (fun _ : Unit => v) ∈ LinearMap.range (J xZero) ↔
      ∃ a ∈ AffinePlane, ∃ b ∈ AffinePlane, a + b * X 0 = v := by
  constructor
  · rintro ⟨d, hd⟩
    have ha : xZero.program.output (d.2 ()) ∈ AffinePlane := by
      change xZero.program.output (d.2 ()) ∈ (Program.empty : Program 2 0).span
      rw [← zero_examples_same_span.2]
      exact (xZero.program.mem_span_iff _).mpr ⟨_, rfl⟩
    have hb : AffineForm.eval (d.1 0).2 Program.empty.registers ∈ AffinePlane :=
      (Program.empty.mem_span_iff _).mpr ⟨_, rfl⟩
    refine ⟨_, ha, _, hb, ?_⟩
    have he := congrFun hd ()
    change J (singleProduct (inputForm 0 0) 0) d () = v at he
    rw [singleProduct_J] at he
    simpa [xZero, singleProduct] using he
  · rintro ⟨a, ha, b, hb, rfl⟩
    change a ∈ (Program.empty : Program 2 0).span at ha
    rw [← zero_examples_same_span.2] at ha
    obtain ⟨g, hg⟩ := (xZero.program.mem_span_iff _).mp ha
    obtain ⟨h, hh⟩ := ((Program.empty : Program 2 0).mem_span_iff _).mp hb
    change h.eval Program.empty.registers = b at hh
    refine ⟨⟨stageDirection 0 h, fun _ => g⟩, funext fun i => ?_⟩
    cases i
    change J (singleProduct (inputForm 0 0) 0) _ () = _
    rw [singleProduct_J]
    change xZero.program.output g + _ = a + b * X 0
    rw [hg]
    simp [hh]

theorem xy_obstructed_at_zeroZero :
    obstruction zeroZero (fun _ => X 0 * X 1) ≠ 0 := by
  intro ho
  obtain ⟨d, hd⟩ := (obstruction_zero_iff _ _).mp ho
  have he : (fun _ : Unit => (X 0 * X 1 : Polynomials 2)) ∈ LinearMap.range (J zeroZero) :=
    ⟨d, funext fun i => (J_eq_dual _ _ _).trans (hd i)⟩
  have hm := (zeroZero_image _).mp he
  obtain ⟨g, hg⟩ := (Program.empty.mem_span_iff _).mp hm
  have hdeg := (Program.empty : Program 2 0).output_degree_le g
  rw [hg, totalDegree_mul_of_isDomain (X_ne_zero _) (X_ne_zero _), totalDegree_X, totalDegree_X] at hdeg
  omega

theorem xy_lifts_at_xZero : obstruction xZero (fun _ => X 0 * X 1) = 0 := by
  apply (obstruction_zero_iff _ _).mpr
  refine ⟨⟨stageDirection 0 (inputForm 0 1), 0⟩, fun i => ?_⟩
  cases i
  rw [← J_eq_dual]
  unfold xZero
  rw [singleProduct_J]
  simp [Program.output, mul_comm]

end Incidence.ProductWitnessTangent
