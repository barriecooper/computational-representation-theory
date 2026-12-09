module

public import CRT.Analytic.MEL.MultivariateExtraction
public import CRT.Algebraic.Programs.UnivariateProduct

namespace Incidence.MELMultivariateControls

open Set Complex MvPolynomial
open MELMultivariateFiltration MELMultivariateArithmetic

private noncomputable abbrev x : Polynomials 2 := X 0
private noncomputable abbrev y : Polynomials 2 := X 1

example (i : Fin r) : Represents (⊥ : Submodule ℂ (Functions r)) (fun z => z i) (X i) := by
  simpa only [eval_X] using Represents.polynomial (⊥ : Submodule ℂ (Functions r)) (X i)

example (a : ℂ) : Represents (⊥ : Submodule ℂ (Functions r)) (fun _ => a) (C a) := by
  simpa only [eval_C] using Represents.polynomial (⊥ : Submodule ℂ (Functions r)) (C a)

example : Represents (⊥ : Submodule ℂ (Functions r)) 0 0 := Represents.zero _

private theorem exp_top {g : Functions r} (hg : Differentiable ℂ g) :
    Represents ⊤ (exp ∘ g) (C (exp (g 0))) :=
  Represents.exp Submodule.mem_top Submodule.mem_top hg

example (i : Fin r) (c : ℂ) :
    Represents ⊤ (fun z : MELCoordinates r => exp (z i + c)) (C (exp c)) := by
  simpa [Function.comp_def] using exp_top ((differentiable_apply i).add_const c :
    Differentiable ℂ (fun z : MELCoordinates r => z i + c))

example (i : Fin r) :
    Represents ⊤ (fun z : MELCoordinates r => exp (z i) * exp (-z i)) 1 := by
  have h : Differentiable ℂ (fun z : MELCoordinates r => z i) := differentiable_apply i
  simpa [Function.comp_def, Pi.mul_def, Pi.neg_def] using (exp_top h).mul (exp_top h.neg)

example (hB : PolynomialExponentialIndependence) (c : ℂ) (hc : exp c = 1)
    (W : Submodule ℂ (Functions 2)) (h1 : (fun _ => 1) ∈ W)
    (hx : (fun z => z 0) ∈ W) (hy : (fun z => z 1) ∈ W) :
    (fun z => z 0 + z 1 + c) ∈ W := by
  have hX := Represents.exp h1 hx (differentiable_apply 0)
  have hY := Represents.exp h1 hy (differentiable_apply 1)
  have hd : Differentiable ℂ (fun z : MELCoordinates 2 => z 0 + z 1 + c) :=
    ((differentiable_apply 0).add (differentiable_apply 1)).add_const c
  apply Represents.log_mem hB h1 hd
  have he : exp ∘ (fun z : MELCoordinates 2 => z 0 + z 1 + c) =
      (exp ∘ (fun z : MELCoordinates 2 => z 0)) * (exp ∘ (fun z : MELCoordinates 2 => z 1)) := by
    funext z
    simp [Function.comp_def, exp_add, hc]
  rw [he]
  exact hX.mul hY

noncomputable def xy : Program 2 1 := Program.empty.push (.select 1) (.select 2)

theorem xy_output : xy.output (.select 3) = x * y := by
  simp only [Program.output, AffineForm.eval_select, xy, Program.registers]
  rfl

/-- The first product is reused by two later instructions and the final
affine form adds their results. -/
noncomputable def shared : Program 2 3 :=
  (xy.push (.select 3) (.select 1)).push (.select 4) (.select 2)

theorem shared_output :
    shared.output (fun i => if i = 3 ∨ i = 4 then 1 else 0) = (x * y) * y + (x * y) * x := by
  norm_num [Program.output, AffineForm.eval, Fin.sum_univ_succ]
  simp only [shared, xy, Program.registers, AffineForm.eval_select]
  rfl

example (p : Program 1 n) (q : MELArithmetic.Program n) :
    p.instructionSlots + (1 + (1 + n)) = q.instructionSlots + (n + 2) ∧
    p.instructionGates + 2 * (n + 1) = q.instructionGates + 2 * (n + 1) := by
  rw [p.slots_with_output, q.slots_with_output, p.gates_with_output, q.gates_with_output]
  norm_num

private def productNode (v : Fin 3) : OperandNode (Fin 2) ℂ MELGate :=
  if v = 0 then .input 0 else if v = 1 then .input 1 else .gate .mul 2

private def productOperand (v : Fin 3) (i : Fin (productNode v).arity) : Fin 3 :=
  if i.val = 0 then 0 else 1

/-- Two actual input leaves and one reachable multiplication with unit scales. -/
def productCircuit : MELMultivariateCircuit 2 (Fin 3) where
  dag :=
    { rankBound := 3
      rank := id
      node := productNode
      operand := productOperand
      operand_lt := by
        intro v i
        fin_cases v
        · exact i.elim0
        · exact i.elim0
        · fin_cases i <;> decide
      outputCount := 1
      output := fun _ => 2 }
  arity_eq := by
    intro v op n h
    fin_cases v <;> simp [productNode] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  singleOutput := rfl
  scale := fun _ _ => 1
  outputScale := 1

private def productValue (v : Fin 3) (z : MELCoordinates 2) : ℂ :=
  if v = 0 then z 0 else if v = 1 then z 1 else z 0 * z 1

def productAssignment : productCircuit.Assignment univ (fun z => eval z (x * y)) where
  value := productValue
  holo := by
    intro v _
    fin_cases v
    · exact (differentiable_apply 0 :
        Differentiable ℂ (fun z : MELCoordinates 2 => z 0)).differentiableOn
    · exact (differentiable_apply 1 :
        Differentiable ℂ (fun z : MELCoordinates 2 => z 1)).differentiableOn
    · exact ((differentiable_apply 0).mul (differentiable_apply 1) :
        Differentiable ℂ (fun z : MELCoordinates 2 => z 0 * z 1)).differentiableOn
  equation := by
    intro v _ z _
    fin_cases v <;> constructor <;> intro i h
    all_goals simp [productCircuit, productNode] at h
    all_goals first
    | subst i; rfl
    | change z 0 * z 1 = (1 * z 0) * (1 * z 1)
      simp
  readout := by
    intro z _
    simp [productCircuit, MELMultivariateCircuit.output, productValue, x, y]

theorem productCircuit_reachable_count :
    Nat.card {v // productCircuit.IsReachableMul v} = 1 := by
  classical
  have h2 : productCircuit.IsReachableMul 2 :=
    ⟨productCircuit.output_reachable, 2, rfl⟩
  let e : {v // productCircuit.IsReachableMul v} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨2, h2⟩
      left_inv := by
        rintro ⟨v, _, n, hn⟩
        apply Subtype.ext
        fin_cases v <;> simp [productCircuit, productNode] at hn ⊢
      right_inv := by intro u; cases u; rfl }
  rw [Nat.card_congr e]
  simp

example (hB : PolynomialExponentialIndependence) :
    ∃ t ≤ 1, ∃ p : Program 2 t, ∃ form : AffineForm 2 t, p.output form = x * y := by
  simpa only [productCircuit_reachable_count] using
    productCircuit.extract_entire_product_program hB (x * y) productAssignment

end Incidence.MELMultivariateControls
