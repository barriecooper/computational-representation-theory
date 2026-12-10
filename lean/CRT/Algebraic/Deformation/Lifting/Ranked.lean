module

public import CRT.Algebraic.Deformation.Lifting.Framed
public import CRT.Algebraic.Deformation.Quivers.Transfer
public import CRT.Algebraic.Deformation.JointReplay

@[expose] public section

namespace Incidence.ProductWitnessQuiver

open Matrix Linearized MELMultivariateFiltration ProductWitnessTangent ProjectiveProductPrograms

noncomputable def rankedStateEquiv (p : MELMultivariateArithmetic.Program r t) :
    (Fin t → Polynomials r) ≃ₗ[ℂ] (Fin t → Polynomials r) :=
  LinearEquiv.ofLinearMap
    ((1 - propagation p).mulVecLin.restrictScalars ℂ)
    ((transfer p).mulVecLin.restrictScalars ℂ)
    (LinearMap.ext fun x => by
      change (1 - propagation p) *ᵥ (transfer p *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, state_mul_transfer, Matrix.one_mulVec])
    (LinearMap.ext fun x => by
      change transfer p *ᵥ ((1 - propagation p) *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, transfer_mul_state, Matrix.one_mulVec])

noncomputable def rankedSystem (p : TupleProgram r t ι) :
    System ℂ (Fin t → Polynomials r) (Fin t → Polynomials r) (Direction r t ι)
      (ι → Polynomials r) where
  state := (rankedStateEquiv p.program).toLinearMap
  forcing := (injection p.program).comp (LinearMap.fst ℂ _ _)
  observe := (readoutPropagation p).mulVecLin.restrictScalars ℂ
  direct := (readoutInjection p).comp (LinearMap.snd ℂ _ _)

theorem rankedSystem_eliminate (p : TupleProgram r t ι) :
    (rankedSystem p).eliminate (rankedStateEquiv p.program) = J p := by
  rw [J_eq_transfer]
  unfold System.eliminate
  exact add_comm _ _

/-- The upstream ranked state can be eliminated in series. The downstream
fibre is fed by the actual coefficient differential of the ranked program. -/
noncomputable def rankedSeriesLift (p : TupleProgram r t ι)
    {U Z O : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup O] [Module ℂ O] (G : System ℂ U Z (ι → Polynomials r) O)
    (d : Direction r t ι) :
    ((rankedSystem p).series G).Lift d ≃ G.Lift (J p d) := by
  rw [← rankedSystem_eliminate p]
  exact (rankedSystem p).seriesLiftEliminate G (rankedStateEquiv p.program) rfl d

theorem ranked_register_lift (p : TupleProgram r t ι) (d : Direction r t ι) :
    (rankedSystem p).state (chronological (registerDerivative p.program d.1)) =
      (rankedSystem p).forcing d :=
  (AffineFeedback.equilibrium_iff_residual (propagation p.program) _ _).mp (register_equation p.program d.1)

noncomputable def rankedRegisterWitness (p : TupleProgram r t ι) (d : Direction r t ι) :
    (rankedSystem p).Lift d :=
  ⟨chronological (registerDerivative p.program d.1), ranked_register_lift p d⟩

/-- Assemble the two actual blocks of dual registers and take their tangent
components in the ranked residual equation's chronological order. -/
theorem ranked_joint_registerWitness (source : MELMultivariateArithmetic.Program s k)
    (T : Fin r → MELMultivariateArithmetic.AffineForm s k) (p : TupleProgram r t ι)
    (dQ : PrefixDirection r s k) (dP : Direction r t ι) :
    (rankedRegisterWitness (replayTuple source T p) (jointDirection T p (dQ, dP))).val =
      chronological (fun j => (joinRegisters (dualRegisters source dQ.1)
        (movingReplay source T dQ ∘ dualRegisters p.program dP.1) j).snd) := by
  change chronological (registerDerivative (replayProgram source T p.program)
    (jointStages T p.program (dQ, dP.1))) = _
  rw [registerDerivative_eq_dual, joint_dualRegisters]

theorem ranked_replay_combines_responses (source : MELMultivariateArithmetic.Program s k)
    (T : Fin r → MELMultivariateArithmetic.AffineForm s k) (p : TupleProgram r t ι) :
    ((rankedSystem (replayTuple source T p)).eliminate
      (rankedStateEquiv (replayTuple source T p).program)).comp (jointDirection T p) =
        (prefixResponse source T p).coprod (targetResponse source T p) := by
  rw [rankedSystem_eliminate, joint_J_square]

end Incidence.ProductWitnessQuiver
