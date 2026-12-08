module

public import CRT.Algebraic.Deformation.Results.SquareFold
public import CRT.Algebraic.Deformation.AffineTransport

@[expose] public section

namespace Incidence.ProductWitnessQuiver

open Matrix MvPolynomial
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms ProductWitnessTangent

/-- Keep each stored coefficient in its old slot and add a zero coefficient
for the extra oldest register. -/
def padSquareForm : AffineForm 1 t →ₗ[ℂ] AffineForm 1 (t + 1) :=
  LinearMap.pi (Fin.lastCases 0 (fun i => LinearMap.proj i))

theorem padSquareForm_apply (f : AffineForm 1 t) :
    padSquareForm f = Fin.lastCases 0 f := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [padSquareForm]

/-- The right operand uses the older copy; its constant and input slots
are still transported in full. -/
def routeSquareRight : AffineForm 1 1 →ₗ[ℂ] AffineForm 1 2 :=
  LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1, 0, LinearMap.proj 2]

theorem routeSquareRight_apply (f : AffineForm 1 1) :
    routeSquareRight f = ![f 0, f 1, 0, f 2] := by
  funext i
  fin_cases i <;> simp [routeSquareRight]

def squareFoldStageDirection : StageForms 1 2 ℂ →ₗ[ℂ] StageForms 1 3 ℂ :=
  LinearMap.pi (Fin.lastCases
    ((padSquareForm.prodMap routeSquareRight).comp (LinearMap.proj (1 : Fin 2)))
    (Fin.lastCases
      ((padSquareForm.prodMap padSquareForm).comp (LinearMap.proj (0 : Fin 2)))
      (Fin.lastCases (LinearMap.proj (0 : Fin 2)) (fun i => i.elim0))))

def squareFoldDirection : Direction 1 2 Unit →ₗ[ℂ] Direction 1 3 Unit :=
  (squareFoldStageDirection.comp (LinearMap.fst ℂ _ _)).prod
    ((LinearMap.pi fun i => padSquareForm.comp (LinearMap.proj i)).comp (LinearMap.snd ℂ _ _))

theorem squareFoldStage_zero (d : StageForms 1 2 ℂ) :
    squareFoldStageDirection d 0 = d 0 := rfl

theorem squareFoldStage_one (d : StageForms 1 2 ℂ) :
    squareFoldStageDirection d 1 = (padSquareForm (d 0).1, padSquareForm (d 0).2) := rfl

theorem squareFoldStage_two (d : StageForms 1 2 ℂ) :
    squareFoldStageDirection d 2 = (padSquareForm (d 1).1, routeSquareRight (d 1).2) := rfl

theorem eval_square_slots (f : AffineForm 1 t) (v : Fin t → Polynomials 1) :
    f.eval v = C (f 0) + C (f 1) * X 0 + ∑ j, C (f (registerSlot j)) * v j := by
  rw [← evaluateForm_baseline, evaluateForm_slots]
  rw [Fin.sum_univ_one]
  have hc : constantSlot 1 t = 0 := Fin.ext (by simp [constantSlot])
  have hi : inputSlot t (0 : Fin 1) = 1 := by
    apply Fin.ext
    change 1 = 1 % (1 + (1 + t))
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [hc, hi]

theorem eval_pad_square (f : AffineForm 1 t) (v : Fin t → Polynomials 1)
    (w : Fin (t + 1) → Polynomials 1) (h : ∀ i, w i.castSucc = v i) :
    (padSquareForm f).eval w = f.eval v := by
  rw [eval_square_slots, eval_square_slots, Fin.sum_univ_castSucc, padSquareForm_apply]
  have hc (i : Fin t) : registerSlot (r := 1) i.castSucc = (registerSlot i).castSucc := rfl
  have hl : registerSlot (r := 1) (Fin.last t) = Fin.last (1 + (1 + t)) := by
    apply Fin.ext
    simp [registerSlot]
  have h₀ : Fin.lastCases (0 : ℂ) f (0 : Fin (1 + (1 + (t + 1)))) = f 0 := by
    have he : (0 : Fin (1 + (1 + t))).castSucc = 0 := Fin.ext (by simp)
    rw [← he, Fin.lastCases_castSucc]
  have h₁ : Fin.lastCases (0 : ℂ) f (1 : Fin (1 + (1 + (t + 1)))) = f 1 := by
    have he : (1 : Fin (1 + (1 + t))).castSucc = 1 := by
      apply Fin.ext
      change 1 % (1 + (1 + t)) = 1 % (1 + (1 + t) + 1)
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [← he, Fin.lastCases_castSucc]
  have hlast : @Fin.lastCases (1 + (1 + t)) (fun _ => ℂ) 0 f (Fin.last (1 + (1 + t))) = 0 :=
    @Fin.lastCases_last (1 + (1 + t)) (fun _ => ℂ) 0 f
  simp only [h₀, h₁, hc, hl, Fin.lastCases_castSucc, hlast, h,
    map_zero, zero_mul, add_zero]

theorem eval_route_square (f : AffineForm 1 1) :
    (routeSquareRight f).eval copiedSquarePrefix.registers = f.eval firstSquare.registers := by
  rw [eval_square_slots, eval_square_slots, routeSquareRight_apply, copiedSquarePrefix_registers,
    Fin.sum_univ_two, Fin.sum_univ_one, firstSquare_register]
  change C (f 0) + C (f 1) * X 0 +
    (C (0 : ℂ) * X 0 ^ 2 + C (f 2) * X 0 ^ 2) = _
  have hs : registerSlot (r := 1) (0 : Fin 1) = 2 := Fin.ext (by decide)
  rw [hs]
  simp

private theorem square_shared_injection (d : StageForms 1 2 ℂ) :
    injection sharedSquare.program d =
      ![localInjection Program.empty (inputForm 0 0) (inputForm 0 0) (d 0),
        localInjection firstSquare (registerForm 0) (registerForm 0) (d 1)] := by
  funext i
  fin_cases i
  · change injection (firstSquare.push (registerForm 0) (registerForm 0)) d
      ((0 : Fin 1).castSucc) = _
    rw [injection_castSucc]
    change injection (Program.empty.push (inputForm 0 0) (inputForm 0 0)) d.prefix (Fin.last 0) = _
    rw [injection_last]
    rfl
  · exact injection_last firstSquare (registerForm 0) (registerForm 0) d

private theorem square_copied_injection (d : StageForms 1 3 ℂ) :
    injection copiedSquare.program d =
      ![localInjection Program.empty (inputForm 0 0) (inputForm 0 0) (d 0),
        localInjection firstSquare (inputForm 1 0) (inputForm 1 0) (d 1),
        localInjection copiedSquarePrefix (registerForm 0) (registerForm 1) (d 2)] := by
  funext i
  fin_cases i
  · change injection (copiedSquarePrefix.push (registerForm 0) (registerForm 1)) d
      ((0 : Fin 1).castSucc.castSucc) = _
    rw [injection_castSucc]
    change injection (firstSquare.push (inputForm 1 0) (inputForm 1 0)) d.prefix
      ((0 : Fin 1).castSucc) = _
    rw [injection_castSucc]
    change injection (Program.empty.push (inputForm 0 0) (inputForm 0 0)) d.prefix.prefix (Fin.last 0) = _
    rw [injection_last]
    rfl
  · change injection (copiedSquarePrefix.push (registerForm 0) (registerForm 1)) d
      (Fin.last 1).castSucc = _
    rw [injection_castSucc]
    change injection (firstSquare.push (inputForm 1 0) (inputForm 1 0)) d.prefix (Fin.last 1) = _
    rw [injection_last]
    rfl
  · exact injection_last copiedSquarePrefix (registerForm 0) (registerForm 1) d

private theorem copied_input_injection (l r : AffineForm 1 0) :
    localInjection firstSquare (inputForm 1 0) (inputForm 1 0)
      (padSquareForm l, padSquareForm r) =
      localInjection Program.empty (inputForm 0 0) (inputForm 0 0) (l, r) := by
  rw [localInjection_apply, localInjection_apply]
  simp only [eval_inputForm]
  have h (j : Fin 0) : firstSquare.registers j.castSucc = Program.empty.registers j := j.elim0
  rw [eval_pad_square _ _ _ h, eval_pad_square _ _ _ h]

private theorem copied_final_injection (l r : AffineForm 1 1) :
    localInjection copiedSquarePrefix (registerForm 0) (registerForm 1)
      (padSquareForm l, routeSquareRight r) =
      localInjection firstSquare (registerForm 0) (registerForm 0) (l, r) := by
  have h (j : Fin 1) : copiedSquarePrefix.registers j.castSucc = firstSquare.registers j := by
    fin_cases j
    change copiedSquarePrefix.registers 0 = firstSquare.registers 0
    rw [copiedSquarePrefix_registers, firstSquare_register]
    rfl
  rw [localInjection_apply, localInjection_apply]
  simp only [eval_registerForm]
  rw [eval_pad_square _ _ _ h, eval_route_square, copiedSquarePrefix_registers, firstSquare_register]
  rfl

theorem squareFold_injection (d : Direction 1 2 Unit) :
    injection copiedSquare.program (squareFoldDirection d).1 =
      squareDuplication *ᵥ injection sharedSquare.program d.1 := by
  change injection copiedSquare.program (squareFoldStageDirection d.1) = _
  rw [square_copied_injection, square_shared_injection, squareDuplication_apply,
    squareFoldStage_zero, squareFoldStage_one, squareFoldStage_two,
    copied_input_injection, copied_final_injection]
  rfl

theorem squareFold_readoutInjection (d : Direction 1 2 Unit) :
    readoutInjection copiedSquare (squareFoldDirection d).2 = readoutInjection sharedSquare d.2 := by
  funext i
  cases i
  rw [readoutInjection_apply, readoutInjection_apply]
  change (padSquareForm (d.2 ())).eval copiedSquare.program.registers =
    (d.2 ()).eval sharedSquare.program.registers
  apply eval_pad_square
  intro j
  fin_cases j
  · have h₁ := copiedSquare_output
    have h₂ := sharedSquare_output
    change copiedSquare.program.output (registerForm 0) = _ at h₁
    change sharedSquare.program.output (registerForm 0) = _ at h₂
    rw [Program.output, eval_registerForm] at h₁ h₂
    exact h₁.trans h₂.symm
  · change copiedSquarePrefix.registers 0 = firstSquare.registers 0
    rw [copiedSquarePrefix_registers, firstSquare_register]
    rfl

theorem squareFold_J (d : Direction 1 2 Unit) :
    J copiedSquare (squareFoldDirection d) = J sharedSquare d :=
  framed_J _ _ _ _ _ squareFold_propagation (squareFold_injection d)
    squareFold_readout (squareFold_readoutInjection d)

/-- Opposite first-stage perturbations are legal directions of the
duplicated program. The final operands and readout are held fixed. -/
def squareIndependentDirection (d : StageForms 1 1 ℂ) : Direction 1 3 Unit :=
  (Fin.lastCases (0, 0) (Fin.lastCases (padSquareForm (-(d 0).1),
    padSquareForm (-(d 0).2)) d), 0)

theorem squareIndependent_injection (d : StageForms 1 1 ℂ) :
    injection copiedSquare.program (squareIndependentDirection d).1 =
      squareDifference (localInjection Program.empty (inputForm 0 0) (inputForm 0 0) (d 0)) := by
  rw [square_copied_injection]
  change ![localInjection Program.empty (inputForm 0 0) (inputForm 0 0) (d 0),
    localInjection firstSquare (inputForm 1 0) (inputForm 1 0)
      (padSquareForm (-(d 0).1), padSquareForm (-(d 0).2)),
    localInjection copiedSquarePrefix (registerForm 0) (registerForm 1) (0, 0)] = _
  rw [copied_input_injection, show (-(d 0).1, -(d 0).2) = -(d 0) from rfl, map_neg,
    show ((0, 0) : AffineForm 1 2 × AffineForm 1 2) = 0 from rfl, map_zero]
  rfl

theorem squareIndependent_J (d : StageForms 1 1 ℂ) :
    J copiedSquare (squareIndependentDirection d) = 0 := by
  rw [readout_transfer, squareIndependent_injection, squareDifference_transfer,
    (squareDifference_output_blind _).2]
  change 0 + readoutInjection copiedSquare 0 = 0
  rw [map_zero, add_zero]

theorem squareFoldDirection_mem_ker {d : Direction 1 2 Unit}
    (h : d ∈ LinearMap.ker (J sharedSquare)) :
    squareFoldDirection d ∈ LinearMap.ker (J copiedSquare) := by
  rw [LinearMap.mem_ker] at h ⊢
  rw [squareFold_J, h]

noncomputable def squareFoldObstruction :
    ObstructionSpace sharedSquare →ₗ[ℂ] ObstructionSpace copiedSquare :=
  (LinearMap.range (J sharedSquare)).liftQ (LinearMap.range (J copiedSquare)).mkQ (by
    rintro _ ⟨d, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨squareFoldDirection d, squareFold_J d⟩)

end Incidence.ProductWitnessQuiver
