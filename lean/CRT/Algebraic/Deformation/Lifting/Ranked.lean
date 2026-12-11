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

open MELMultivariateArithmetic

/-- Splitting the actual chronological register frame at the replay boundary. -/
def replayRegisterJoin (k t : ℕ) :
    ((Fin k → Polynomials s) × (Fin t → Polynomials s)) ≃ₗ[ℂ] (Fin (k+t) → Polynomials s) where
  toFun v := Fin.addCases v.1 v.2
  invFun w := (fun i => w (Fin.castAdd t i), fun j => w (Fin.natAdd k j))
  left_inv v := by
    apply Prod.ext <;> funext i
    · change Fin.addCases v.1 v.2 (Fin.castAdd t i) = v.1 i
      rw [Fin.addCases_left]
    · change Fin.addCases v.1 v.2 (Fin.natAdd k i) = v.2 i
      rw [Fin.addCases_right]
  right_inv w := funext (Fin.addCases (fun i => Fin.addCases_left i)
    (fun j => Fin.addCases_right j))
  map_add' v w := funext (Fin.addCases (fun i => by simp) (fun j => by simp))
  map_smul' a v := funext (Fin.addCases (fun i => by simp) (fun j => by simp))

theorem replay_propagation_prefix (source : Program s k) (T : Fin r → AffineForm s k)
    (p : Program r t) (i j : Fin k) :
    propagation (replayProgram source T p) (Fin.castAdd t i) (Fin.castAdd t j) =
      propagation source i j := by
  induction p with
  | empty => rfl
  | push p l h ih =>
    rw [replayProgram, ← Fin.castSucc_castAdd, ← Fin.castSucc_castAdd,
      propagation_castSucc_castSucc, ih]

theorem replay_propagation_no_back_edge (source : Program s k) (T : Fin r → AffineForm s k)
    (p : Program r t) (i : Fin k) (j : Fin t) :
    propagation (replayProgram source T p) (Fin.castAdd t i) (Fin.natAdd k j) = 0 := by
  apply propagation_zero_of_le
  change i.val ≤ k + j.val
  have hi := i.isLt
  omega

theorem replay_residual_prefix (source : Program s k) (T : Fin r → AffineForm s k)
    (p : Program r t) (v : (Fin k → Polynomials s) × (Fin t → Polynomials s))
    (i : Fin k) :
    rankedStateEquiv (replayProgram source T p) (replayRegisterJoin k t v) (Fin.castAdd t i) =
      rankedStateEquiv source v.1 i := by
  classical
  simp only [rankedStateEquiv, LinearEquiv.coe_ofLinearMap, LinearMap.restrictScalars_apply,
    Matrix.mulVecLin_apply]
  change ((1 - propagation (replayProgram source T p)) *ᵥ
    (fun j => Fin.addCases v.1 v.2 j)) (Fin.castAdd t i) = ((1 - propagation source) *ᵥ v.1) i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Matrix.mulVec, dotProduct]
  simp only [Matrix.sub_apply, Fin.addCases_left, Fin.addCases_right,
    replay_propagation_prefix, replay_propagation_no_back_edge, Matrix.one_apply]
  have hd (j : Fin t) : Fin.castAdd t i ≠ Fin.natAdd k j := by
    intro he
    have h := congrArg Fin.val he
    change i.val = k + j.val at h
    have hi := i.isLt
    omega
  simp [hd, Fin.castAdd_inj]

/-- The whole ranked replay system over the actual joint parameter space.
Its state and residual coordinates are still the original replay registers. -/
noncomputable def restrictedRankedReplay (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) :
    System ℂ (Fin (k+t) → Polynomials s) (Fin (k+t) → Polynomials s)
      (PrefixDirection r s k × Direction r t ι) (ι → Polynomials s) :=
  let G := rankedSystem (replayTuple source T p)
  ⟨G.state, G.forcing.comp (jointDirection T p), G.observe,
    G.direct.comp (jointDirection T p)⟩

/-- Compare the pulled-back parameter system with unrestricted replay using
the specified joint direction map. The other three maps are identities. -/
noncomputable def restrictedRankedReplayMap (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) :
    (restrictedRankedReplay source T p).Map (rankedSystem (replayTuple source T p)) where
  states := LinearMap.id
  targets := LinearMap.id
  parameters := jointDirection T p
  observations := LinearMap.id
  state_square := by simp [restrictedRankedReplay]
  forcing_square := by simp [restrictedRankedReplay]
  observe_square := by simp [restrictedRankedReplay]
  direct_square := by simp [restrictedRankedReplay]

/-- Write the residual as a prefix equation and a downstream equation. The
downstream residual and observation keep all couplings read from the actual
replayed program. -/
noncomputable def splitRankedReplay (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) :
    System ℂ ((Fin k → Polynomials s) × (Fin t → Polynomials s))
      ((Fin k → Polynomials s) × (Fin t → Polynomials s))
      (PrefixDirection r s k × Direction r t ι) (ι → Polynomials s) :=
  let G := restrictedRankedReplay source T p
  let j := replayRegisterJoin (s := s) k t
  let suffix := (LinearMap.snd ℂ _ _).comp j.symm.toLinearMap
  ⟨((rankedStateEquiv source).toLinearMap.comp (LinearMap.fst ℂ _ _)).prod
      (suffix.comp (G.state.comp j.toLinearMap)),
    j.symm.toLinearMap.comp G.forcing, G.observe.comp j.toLinearMap, G.direct⟩

theorem splitRankedReplay_state (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) :
    (splitRankedReplay source T p).state =
      (replayRegisterJoin k t).symm.toLinearMap.comp
        ((restrictedRankedReplay source T p).state.comp (replayRegisterJoin k t).toLinearMap) := by
  apply LinearMap.ext
  intro v
  apply Prod.ext
  · funext i
    change rankedStateEquiv source v.1 i = _
    have h := (replay_residual_prefix source T p.program v i).symm
    exact h
  · rfl

/-- The comparison keeps the joint parameters and outputs fixed and gives
inverse state and residual reindexings with all four framed squares. -/
noncomputable def splitRankedReplayIso (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) :
    (splitRankedReplay source T p).Iso (restrictedRankedReplay source T p) := by
  let j := replayRegisterJoin (s := s) k t
  let F := splitRankedReplay source T p
  let G := restrictedRankedReplay source T p
  have hs := splitRankedReplay_state source T p
  refine ⟨⟨j.toLinearMap, j.toLinearMap, LinearMap.id, LinearMap.id, ?_, ?_, ?_, ?_⟩,
    ⟨j.symm.toLinearMap, j.symm.toLinearMap, LinearMap.id, LinearMap.id, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    change G.state (j v) = j (F.state v)
    rw [hs]
    exact (j.apply_symm_apply _).symm
  · apply LinearMap.ext
    intro d
    exact (j.apply_symm_apply _).symm
  · rfl
  · rfl
  · apply LinearMap.ext
    intro v
    change F.state (j.symm v) = j.symm (G.state v)
    rw [hs]
    change j.symm (G.state (j (j.symm v))) = _
    rw [j.apply_symm_apply]
  · rfl
  · apply LinearMap.ext
    intro v
    change G.observe (j (j.symm v)) = G.observe v
    rw [j.apply_symm_apply]
  · rfl
  · apply System.Map.eq_of_components
    · exact LinearMap.ext j.symm_apply_apply
    · exact LinearMap.ext j.symm_apply_apply
    · rfl
    · rfl
  · apply System.Map.eq_of_components
    · exact LinearMap.ext j.apply_symm_apply
    · exact LinearMap.ext j.apply_symm_apply
    · rfl
    · rfl

/-- Transport the existing ranked witness into the two-block system,
without supplying any additional replay directions. -/
noncomputable def splitRankedWitness (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) (dQ : PrefixDirection r s k) (dP : Direction r t ι) :
    (splitRankedReplay source T p).Lift (dQ, dP) :=
  ((splitRankedReplayIso source T p).liftEquiv (dQ, dP)).symm
    (rankedRegisterWitness (replayTuple source T p) (jointDirection T p (dQ, dP)))

theorem splitRankedWitness_registers (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) (dQ : PrefixDirection r s k) (dP : Direction r t ι) :
    replayRegisterJoin k t (splitRankedWitness source T p dQ dP).val =
      chronological (fun j => (joinRegisters (dualRegisters source dQ.1)
        (movingReplay source T dQ ∘ dualRegisters p.program dP.1) j).snd) := by
  rw [← ranked_joint_registerWitness source T p dQ dP]
  change replayRegisterJoin k t ((replayRegisterJoin k t).symm _) = _
  rw [LinearEquiv.apply_symm_apply]

theorem splitRankedWitness_readout (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) (dQ : PrefixDirection r s k) (dP : Direction r t ι) :
    (splitRankedReplay source T p).observe (splitRankedWitness source T p dQ dP).val +
      (splitRankedReplay source T p).direct (dQ, dP) =
        prefixResponse source T p dQ + targetResponse source T p dP := by
  let q := replayTuple source T p
  let d := jointDirection T p (dQ, dP)
  have he := (rankedSystem q).eliminate_eq (rankedStateEquiv q.program) rfl d
    (rankedRegisterWitness q d)
  rw [rankedSystem_eliminate] at he
  change (rankedSystem q).observe (replayRegisterJoin k t ((replayRegisterJoin k t).symm
    (rankedRegisterWitness q d).val)) + (rankedSystem q).direct d = _
  rw [LinearEquiv.apply_symm_apply, ← he]
  exact LinearMap.congr_fun (joint_J_square source T p) (dQ, dP)

/-- Baseline values supplied to a downstream instruction by substitution,
in newest-first storage order. -/
noncomputable def replayBaseline (source : Program s k) (T : Fin r → AffineForm s k)
    (p : Program r t) : Fin (k + t) → Polynomials s :=
  joinRegisters source.registers (replaySubstitution source T ∘ p.registers)

/-- Append the row contributed by each target instruction. Earlier rows
receive a zero in the new column, which rules out a back edge. -/
noncomputable def instructionPropagation (source : Program s k) (T : Fin r → AffineForm s k) :
    (p : Program r t) → Matrix (Fin (k + t)) (Fin (k + t)) (Polynomials s)
  | .empty => propagation source
  | .push p l h =>
    let left := prefixPullForm T l
    let right := prefixPullForm T h
    let base := replayBaseline source T p
    Matrix.of fun i =>
      Fin.lastCases (Fin.lastCases 0 (fun j =>
        MvPolynomial.C (left (registerSlot j.rev)) * AffineForm.eval right base +
        MvPolynomial.C (right (registerSlot j.rev)) * AffineForm.eval left base))
        (fun i => Fin.lastCases 0 (fun j => instructionPropagation source T p i j)) i

theorem instructionPropagation_eq (source : Program s k) (T : Fin r → AffineForm s k)
    (p : Program r t) :
    instructionPropagation source T p = propagation (replayProgram source T p) := by
  induction p with
  | empty => rfl
  | push p l h ih =>
    simp only [instructionPropagation, replayProgram, propagation, arrowWeight, ih,
      replay_registers, replayBaseline]
    rfl

/-- The prefix forcing uses only source directions. Each downstream row
evaluates the joint variation of its two affine forms at the baseline. -/
noncomputable def instructionForcing (source : Program s k) (T : Fin r → AffineForm s k) :
    (p : Program r t) →
      (PrefixDirection r s k × StageForms r t ℂ) →ₗ[ℂ] (Fin (k + t) → Polynomials s)
  | .empty => (injection source).comp ((LinearMap.fst ℂ _ _).comp (LinearMap.fst ℂ _ _))
  | .push p l h =>
    let base := replayBaseline source T p
    let interface := (LinearMap.snd ℂ _ _).comp (LinearMap.fst ℂ _ _)
    let tail := LinearMap.snd ℂ _ _
    let left := (jointFormDirection T l).comp
      (interface.prod ((operandMap false).comp tail))
    let right := (jointFormDirection T h).comp
      (interface.prod ((operandMap true).comp tail))
    let last := ((rightMul (AffineForm.eval (prefixPullForm T h) base)).comp
        ((slotEvaluation base).comp left)) +
      ((rightMul (AffineForm.eval (prefixPullForm T l) base)).comp
        ((slotEvaluation base).comp right))
    let old := (instructionForcing source T p).comp
      ((LinearMap.fst ℂ _ _).prod (prefixMap.comp tail))
    LinearMap.pi (Fin.lastCases last (fun i => (LinearMap.proj i).comp old))

theorem instructionForcing_eq (source : Program s k) (T : Fin r → AffineForm s k)
    (p : Program r t) (dQ : PrefixDirection r s k) (d : StageForms r t ℂ) :
    instructionForcing source T p (dQ, d) =
      injection (replayProgram source T p) (jointStages T p (dQ, d)) := by
  induction p with
  | empty => rfl
  | @push t p l h ih =>
    funext i
    refine Fin.lastCases (n := k + t) ?_ (fun j => ?_) i
    · rw [replayProgram, injection_last, jointStages_last, localInjection_apply]
      simp [instructionForcing, rightMul, operandMap, replayBaseline, replay_registers]
    · rw [replayProgram, injection_castSucc, jointStages_prefix, ← ih]
      simp [instructionForcing, prefixMap]
      rfl

/-- Independent assembly in chronological coordinates. No field is defined by
projecting the replayed program. Readout coefficients come from the pulled
target readout, and direct response evaluates its joint slot variation. -/
noncomputable def instructionRankedReplay (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) :
    System ℂ (Fin (k+t) → Polynomials s) (Fin (k+t) → Polynomials s)
      (PrefixDirection r s k × Direction r t ι) (ι → Polynomials s) where
  state := (1 - instructionPropagation source T p.program).mulVecLin.restrictScalars ℂ
  forcing := (instructionForcing source T p.program).comp
    ((LinearMap.fst ℂ _ _).prod ((LinearMap.fst ℂ _ _).comp (LinearMap.snd ℂ _ _)))
  observe := (Matrix.of fun i j : _ =>
    MvPolynomial.C (prefixPullForm T (p.readout i) (registerSlot j.rev))).mulVecLin.restrictScalars ℂ
  direct := LinearMap.pi fun i => (slotEvaluation (replayBaseline source T p.program)).comp
    ((jointFormDirection T (p.readout i)).comp
      (((LinearMap.snd ℂ _ _).comp (LinearMap.fst ℂ _ _)).prod
        ((LinearMap.proj i).comp ((LinearMap.snd ℂ _ _).comp (LinearMap.snd ℂ _ _)))))

theorem instructionRankedReplay_eq (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) :
    instructionRankedReplay source T p = restrictedRankedReplay source T p := by
  unfold instructionRankedReplay restrictedRankedReplay rankedSystem
  dsimp only
  congr 1
  · rw [instructionPropagation_eq]
    rfl
  · exact LinearMap.ext fun d => instructionForcing_eq source T p.program d.1 d.2.1
  · apply LinearMap.ext
    intro d
    funext i
    simp [readoutInjection, jointDirection, replayTuple, replayBaseline, replay_registers]

theorem instructionForcing_prefix (source : Program s k) (T : Fin r → AffineForm s k)
    (p : Program r t) (dQ : PrefixDirection r s k) (d : StageForms r t ℂ) (i : Fin k) :
    instructionForcing source T p (dQ, d) (Fin.castAdd t i) = injection source dQ.1 i := by
  induction p with
  | empty => rfl
  | push p l h ih =>
    rw [← Fin.castSucc_castAdd]
    simp only [instructionForcing, LinearMap.pi_apply, Fin.lastCases_castSucc,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.prod_apply]
    exact ih d.prefix

/-- Downstream residual at a target register. The first sum is the actual
coupling from the prefix, and the second is propagation within the target. -/
theorem instructionRankedReplay_suffix (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) (v : (Fin k → Polynomials s) × (Fin t → Polynomials s))
    (i : Fin t) :
    (instructionRankedReplay source T p).state (replayRegisterJoin k t v) (Fin.natAdd k i) =
      v.2 i -
        (∑ j : Fin k, instructionPropagation source T p.program (Fin.natAdd k i)
          (Fin.castAdd t j) * v.1 j) -
        (∑ j : Fin t, instructionPropagation source T p.program (Fin.natAdd k i)
          (Fin.natAdd k j) * v.2 j) := by
  change ((1 - instructionPropagation source T p.program) *ᵥ
    (fun j => Fin.addCases v.1 v.2 j)) (Fin.natAdd k i) = _
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, sub_sub]

theorem instructionPropagation_no_back_edge (source : Program s k)
    (T : Fin r → AffineForm s k) (p : Program r t) (i : Fin k) (j : Fin t) :
    instructionPropagation source T p (Fin.castAdd t i) (Fin.natAdd k j) = 0 := by
  rw [instructionPropagation_eq]
  exact replay_propagation_no_back_edge source T p i j

/-- Exact seam condition for a joint lift. The upstream equation is solved
using only the source directions. The downstream rows consume the supplied
prefix register variation and the independently assembled forcing. -/
theorem instructionRankedReplay_lift_iff (source : Program s k)
    (T : Fin r → AffineForm s k) (p : TupleProgram r t ι)
    (dQ : PrefixDirection r s k) (dP : Direction r t ι)
    (v : (Fin k → Polynomials s) × (Fin t → Polynomials s)) :
    (instructionRankedReplay source T p).state (replayRegisterJoin k t v) =
      (instructionRankedReplay source T p).forcing (dQ, dP) ↔
    rankedStateEquiv source v.1 = injection source dQ.1 ∧
      ∀ i : Fin t, v.2 i -
        (∑ j : Fin k, instructionPropagation source T p.program (Fin.natAdd k i)
          (Fin.castAdd t j) * v.1 j) -
        (∑ j : Fin t, instructionPropagation source T p.program (Fin.natAdd k i)
          (Fin.natAdd k j) * v.2 j) =
        instructionForcing source T p.program (dQ, dP.1) (Fin.natAdd k i) := by
  have prefixState (i : Fin k) :
      (instructionRankedReplay source T p).state (replayRegisterJoin k t v) (Fin.castAdd t i) =
        rankedStateEquiv source v.1 i := by
    rw [instructionRankedReplay_eq]
    exact replay_residual_prefix source T p.program v i
  change _ = instructionForcing source T p.program (dQ, dP.1) ↔ _
  constructor
  · intro h
    refine ⟨funext fun i => ?_, fun i => ?_⟩
    · rw [← prefixState, h, instructionForcing_prefix]
    · rw [← instructionRankedReplay_suffix, h]
  · rintro ⟨hp, hs⟩
    funext i
    cases i using Fin.addCases with
    | left i => rw [prefixState, instructionForcing_prefix, hp]
    | right i => rw [instructionRankedReplay_suffix]; exact hs i

/-- The instruction assembly inherits the four framed squares, with identity
parameter and observation maps and the actual register join on both rows
and columns. -/
noncomputable def splitInstructionReplayIso (source : Program s k)
    (T : Fin r → AffineForm s k) (p : TupleProgram r t ι) :
    (splitRankedReplay source T p).Iso (instructionRankedReplay source T p) := by
  rw [instructionRankedReplay_eq]
  exact splitRankedReplayIso source T p

/-- The actual dual-register solution in the independently assembled frame. -/
noncomputable def instructionRankedWitness (source : Program s k)
    (T : Fin r → AffineForm s k) (p : TupleProgram r t ι)
    (dQ : PrefixDirection r s k) (dP : Direction r t ι) :
    (instructionRankedReplay source T p).Lift (dQ, dP) :=
  ⟨replayRegisterJoin k t (splitRankedWitness source T p dQ dP).val, by
    rw [instructionRankedReplay_eq]
    exact ((splitRankedReplayIso source T p).liftEquiv (dQ, dP)
      (splitRankedWitness source T p dQ dP)).property⟩

theorem instructionRankedWitness_registers (source : Program s k)
    (T : Fin r → AffineForm s k) (p : TupleProgram r t ι)
    (dQ : PrefixDirection r s k) (dP : Direction r t ι) :
    (instructionRankedWitness source T p dQ dP).val =
      chronological (fun j => (joinRegisters (dualRegisters source dQ.1)
        (movingReplay source T dQ ∘ dualRegisters p.program dP.1) j).snd) :=
  splitRankedWitness_registers source T p dQ dP

theorem instructionRankedWitness_readout (source : Program s k)
    (T : Fin r → AffineForm s k) (p : TupleProgram r t ι)
    (dQ : PrefixDirection r s k) (dP : Direction r t ι) :
    (instructionRankedReplay source T p).observe (instructionRankedWitness source T p dQ dP).val +
      (instructionRankedReplay source T p).direct (dQ, dP) =
        prefixResponse source T p dQ + targetResponse source T p dP := by
  rw [instructionRankedWitness_registers]
  have h := splitRankedWitness_readout source T p dQ dP
  change (restrictedRankedReplay source T p).observe
    (replayRegisterJoin k t (splitRankedWitness source T p dQ dP).val) +
      (restrictedRankedReplay source T p).direct (dQ, dP) = _ at h
  rw [splitRankedWitness_registers] at h
  rw [instructionRankedReplay_eq]
  exact h

theorem ranked_replay_combines_responses (source : MELMultivariateArithmetic.Program s k)
    (T : Fin r → MELMultivariateArithmetic.AffineForm s k) (p : TupleProgram r t ι) :
    ((rankedSystem (replayTuple source T p)).eliminate
      (rankedStateEquiv (replayTuple source T p).program)).comp (jointDirection T p) =
        (prefixResponse source T p).coprod (targetResponse source T p) := by
  rw [rankedSystem_eliminate, joint_J_square]

end Incidence.ProductWitnessQuiver
