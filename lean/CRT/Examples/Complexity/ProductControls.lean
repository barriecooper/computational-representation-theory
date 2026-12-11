module

public import CRT.Complexity.ProductBudgets
public import CRT.Algebraic.Deformation.Lifting.QuadraticRank
public import CRT.Algebraic.Deformation.Results.SquareReplay

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms ProductWitnessQuiver

/-- One existing square register serves the second readout. The first
output is the input coordinate and needs no product. -/
noncomputable def inputAndSquare : TupleProgram 1 1 Bool :=
  ⟨firstSquare, fun b => if b then registerForm 0 else inputForm 1 0⟩

noncomputable def inputAndSquareOutput : AttainableOutput 1 Bool :=
  CountedTuple.attained (⟨1, inputAndSquare⟩ : CountedTuple 1 Bool)

def readoutProjection (b : Bool) : Matrix Unit Bool ℂ := fun _ j => if j = b then 1 else 0

theorem mix_readoutProjection (b : Bool) (v : Bool → Polynomials 1) :
    mix (readoutProjection b) v = fun _ => v b := by
  funext u
  simp [mix_apply, readoutProjection, ite_smul]

theorem inputAndSquare_first :
    (inputAndSquareOutput.mixBy (readoutProjection false)).val = identityTarget.output := by
  change mix (readoutProjection false) inputAndSquare.output = identityTarget.output
  rw [mix_readoutProjection]
  funext u
  change (inputForm 1 (0 : Fin 1)).eval firstSquare.registers =
    (inputForm 0 (0 : Fin 1)).eval (Program.empty : Program 1 0).registers
  rw [eval_inputForm, eval_inputForm]

theorem inputAndSquare_second :
    (inputAndSquareOutput.mixBy (readoutProjection true)).val = fun _ => diagonalQuadratic 1 := by
  change mix (readoutProjection true) inputAndSquare.output = _
  rw [mix_readoutProjection]
  funext u
  change (registerForm (0 : Fin 1)).eval firstSquare.registers = diagonalQuadratic 1
  rw [eval_registerForm, firstSquare_register]
  simp [diagonalQuadratic]

/-- The stored square survives a readout projection that strictly lowers
intrinsic cost and still reports a nonconstant polynomial. -/
theorem inputAndSquare_projection_loses_intrinsic_cost :
    inputAndSquareOutput.minimum = 1 ∧
      (inputAndSquareOutput.mixBy (readoutProjection false)).minimum = 0 ∧
      (inputAndSquareOutput.mixBy (readoutProjection false)).val () = X 0 := by
  have hsq : (inputAndSquareOutput.mixBy (readoutProjection true)).minimum = 1 := by
    apply le_antisymm
    · exact (AttainableOutput.minimum_mixBy_le _ _).trans
        (CountedTuple.minimum_le_products (⟨1, inputAndSquare⟩ : CountedTuple 1 Bool))
    · obtain ⟨p, hp⟩ := (inputAndSquareOutput.mixBy (readoutProjection true)).minimum_mem
      have h := quadraticPolarization_rank_le p ()
      rw [congrFun hp (), congrFun inputAndSquare_second (), diagonalQuadratic_rank] at h
      omega
  refine ⟨le_antisymm (CountedTuple.minimum_le_products
    (⟨1, inputAndSquare⟩ : CountedTuple 1 Bool)) ?_, ?_, ?_⟩
  · simpa only [hsq] using
      AttainableOutput.minimum_mixBy_le (readoutProjection true) inputAndSquareOutput
  · apply Nat.eq_zero_of_le_zero
    exact (AttainableOutput.minimum_le_iff _ _).mpr ⟨identityTarget, inputAndSquare_first.symm⟩
  · rw [congrFun inputAndSquare_first ()]
    exact eval_inputForm _ _

/-- A genuinely affine involution acting on the same attainable outputs. -/
def reflectInput : AffineCoordinates 1 1 ℂ := ⟨fun _ => 1, fun _ _ => -1⟩

theorem reflectInput_X (j : Fin 1) :
    reflectInput.substitution (X j) = 1 - X j := by
  have hj : j = 0 := Fin.eq_zero j
  subst j
  rw [AffineCoordinates.substitution, aeval_X]
  simp [reflectInput, AffineCoordinates.map, AffineCoordinates.values, sub_eq_add_neg]

theorem reflectInput_roundtrip (v : Polynomials 1) :
    reflectInput.substitution (reflectInput.substitution v) = v := by
  have h : reflectInput.substitution.comp reflectInput.substitution = AlgHom.id ℂ (Polynomials 1) := by
    apply MvPolynomial.algHom_ext
    intro j
    change reflectInput.substitution (reflectInput.substitution (X j)) = X j
    rw [reflectInput_X, map_sub, map_one, reflectInput_X, sub_sub_cancel]
  exact DFunLike.congr_fun h v

theorem reflectInput_minimum_eq (v : AttainableOutput 1 ι) :
    (v.pull reflectInput).minimum = v.minimum :=
  AttainableOutput.minimum_pull_eq reflectInput reflectInput v
    (fun i => reflectInput_roundtrip (v.val i))

end Incidence.ProductWitnessTangent
