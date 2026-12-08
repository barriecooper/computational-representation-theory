module

public import CRT.Algebraic.Deformation.InputJet

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial TrivSqZeroExt
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms

/-- Only the old input coefficients multiply moving prefix readouts.
There is no contribution from the constant or replayed-register slots. -/
def prefixVariationForm (f : AffineForm r t) (dT : Fin r → AffineForm s k) :
    AffineForm s (k + t) :=
  Fin.addCases
    (fun _ => ∑ i, f (inputSlot t i) * dT i (constantSlot s k))
    (Fin.addCases (fun j => ∑ i, f (inputSlot t i) * dT i (inputSlot k j))
      (joinRegisters (fun j => ∑ i, f (inputSlot t i) * dT i (registerSlot j))
        (fun _ : Fin t => (0 : ℂ))))

def prefixVariationLinear (f : AffineForm r t) :
    (Fin r → AffineForm s k) →ₗ[ℂ] AffineForm s (k + t) where
  toFun := prefixVariationForm f
  map_add' a b := by
    funext j
    refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (fun i => ?_)) j
    · simp [prefixVariationForm, mul_add, Finset.sum_add_distrib]
    · simp [prefixVariationForm, mul_add, Finset.sum_add_distrib]
    · simp only [prefixVariationForm, registerSlot, Fin.addCases_right, Pi.add_apply, mul_add,
        Finset.sum_add_distrib]
      symm
      simpa only [zero_add, registerSlot] using congrFun
        (joinRegisters_map₂ (· + ·)
          (fun j : Fin k => ∑ l, f (inputSlot t l) * a l (registerSlot j))
          (fun j : Fin k => ∑ l, f (inputSlot t l) * b l (registerSlot j))
          (fun _ : Fin t => (0 : ℂ)) (fun _ : Fin t => (0 : ℂ))) i
  map_smul' c a := by
    funext j
    refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (fun i => ?_)) j
    · simp [prefixVariationForm, smul_eq_mul, Finset.mul_sum, mul_left_comm]
    · simp [prefixVariationForm, smul_eq_mul, Finset.mul_sum, mul_left_comm]
    · simp only [prefixVariationForm, registerSlot, Fin.addCases_right,
        Pi.smul_apply, smul_eq_mul, ← mul_left_comm, ← Finset.mul_sum]
      symm
      simpa only [Function.comp_def, mul_zero, RingHom.id_apply, registerSlot] using congrFun
        (joinRegisters_congr (c * ·)
          (fun j : Fin k => ∑ l, f (inputSlot t l) * a l (registerSlot j))
          (fun _ : Fin t => (0 : ℂ))) i

def jointFormDirection (T : Fin r → AffineForm s k) (f : AffineForm r t) :
    ((Fin r → AffineForm s k) × AffineForm r t) →ₗ[ℂ] AffineForm s (k + t) :=
  (prefixPullFormLinear T).comp (LinearMap.snd ℂ _ _) +
    (prefixVariationLinear f).comp (LinearMap.fst ℂ _ _)

theorem jointFormDirection_apply (T : Fin r → AffineForm s k)
    (f df : AffineForm r t) (dT : Fin r → AffineForm s k) :
    jointFormDirection T f (dT, df) = prefixPullForm T df + prefixVariationForm f dT := rfl

private theorem jetMul (a da b db : ℂ) :
    (liftScalar (r := s) a da) * liftScalar b db =
      liftScalar (a * b) (da * b + a * db) := by
  apply TrivSqZeroExt.ext
  · exact (map_mul C a b).symm
  · rw [DualNumber.snd_mul]
    change C a * C db + C da * C b = C (da * b + a * db)
    rw [map_add, map_mul, map_mul, add_comm]

theorem jointPullForm_jet (T dT : Fin r → AffineForm s k) (f df : AffineForm r t) :
    prefixPullForm (fun i j => liftScalar (r := s) (T i j) (dT i j))
        (fun i => liftScalar (f i) (df i)) =
      fun i => liftScalar (prefixPullForm T f i) (jointFormDirection T f (dT, df) i) := by
  funext i
  refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (fun i => ?_)) i
  · simp only [jointFormDirection_apply, Pi.add_apply, prefixPullForm, prefixVariationForm,
      Fin.addCases_left, jetMul, jetSum, jetAdd, Finset.sum_add_distrib]
    congr 1
    abel
  · simp only [jointFormDirection_apply, Pi.add_apply, prefixPullForm, prefixVariationForm,
      Fin.addCases_left, Fin.addCases_right, jetMul, jetSum, Finset.sum_add_distrib]
  · simp only [jointFormDirection_apply, Pi.add_apply, prefixPullForm, prefixVariationForm,
      Fin.addCases_right, jetMul, jetSum, Finset.sum_add_distrib]
    rw [show joinRegisters _ _ i + joinRegisters _ _ i =
      joinRegisters (fun j => (∑ l, df (inputSlot t l) * T l (registerSlot j)) +
        ∑ l, f (inputSlot t l) * dT l (registerSlot j)) (fun j => df (registerSlot j)) i from by
      simpa only [add_zero] using congrFun
        (joinRegisters_map₂ (· + ·)
          (fun j : Fin k => ∑ l, df (inputSlot t l) * T l (registerSlot j))
          (fun j : Fin k => ∑ l, f (inputSlot t l) * dT l (registerSlot j))
          (fun j : Fin t => df (registerSlot j)) (fun _ : Fin t => (0 : ℂ))) i]
    exact congrFun (joinRegisters_map₂ (fun a b => liftScalar (r := s) a b) _ _ _ _).symm i

abbrev PrefixDirection (r s k : ℕ) := Direction s k (Fin r)

def jointStages (T : Fin r → AffineForm s k) :
    (p : Program r t) → (PrefixDirection r s k × StageForms r t ℂ) →ₗ[ℂ] StageForms s (k + t) ℂ
  | .empty => (LinearMap.fst ℂ _ _).comp (LinearMap.fst ℂ _ _)
  | .push p l h =>
    let old := (jointStages T p).comp
      ((LinearMap.fst ℂ _ _).prod (prefixMap.comp (LinearMap.snd ℂ _ _)))
    let readouts := (LinearMap.snd ℂ _ _).comp (LinearMap.fst ℂ _ _)
    let tail := LinearMap.snd ℂ _ _
    let left := (jointFormDirection T l).comp (readouts.prod ((operandMap false).comp tail))
    let right := (jointFormDirection T h).comp (readouts.prod ((operandMap true).comp tail))
    LinearMap.pi (Fin.lastCases (left.prod right) (fun i => (LinearMap.proj i).comp old))

theorem jointStages_last (T : Fin r → AffineForm s k) (p : Program r t)
    (l h : AffineForm r t) (dQ : PrefixDirection r s k) (d : StageForms r (t + 1) ℂ) :
    jointStages T (p.push l h) (dQ, d) (Fin.last (k + t)) =
      (jointFormDirection T l (dQ.2, (d (Fin.last t)).1),
        jointFormDirection T h (dQ.2, (d (Fin.last t)).2)) := by
  simp [jointStages, operandMap]

theorem jointStages_prefix (T : Fin r → AffineForm s k) (p : Program r t)
    (l h : AffineForm r t) (dQ : PrefixDirection r s k) (d : StageForms r (t + 1) ℂ) :
    (jointStages T (p.push l h) (dQ, d)).prefix = jointStages T p (dQ, d.prefix) := by
  funext i
  simp [jointStages, StageForms.prefix, prefixMap]
  rfl

def jointDirection (T : Fin r → AffineForm s k) (p : TupleProgram r t ι) :
    (PrefixDirection r s k × Direction r t ι) →ₗ[ℂ] Direction s (k + t) ι :=
  ((jointStages T p.program).comp
    ((LinearMap.fst ℂ _ _).prod ((LinearMap.fst ℂ _ _).comp (LinearMap.snd ℂ _ _)))).prod
  (LinearMap.pi fun i => (jointFormDirection T (p.readout i)).comp
    (((LinearMap.snd ℂ _ _).comp (LinearMap.fst ℂ _ _)).prod
      ((LinearMap.proj i).comp ((LinearMap.snd ℂ _ _).comp (LinearMap.snd ℂ _ _)))))

def prefixTuple (source : Program s k) (T : Fin r → AffineForm s k) : TupleProgram s k (Fin r) :=
  ⟨source, T⟩

noncomputable def movingReplay (source : Program s k) (T : Fin r → AffineForm s k)
    (dQ : PrefixDirection r s k) : DualNumber (Polynomials r) →+* DualNumber (Polynomials s) :=
  movingSubstitution (prefixTuple source T).output (J (prefixTuple source T) dQ)

theorem movingReplay_inputs (source : Program s k) (T : Fin r → AffineForm s k)
    (dQ : PrefixDirection r s k) (i : Fin r) :
    movingReplay source T dQ (liftValue (X i) 0) = dualOutput (prefixTuple source T) dQ i := by
  rw [movingReplay, movingSubstitution_X]
  apply TrivSqZeroExt.ext
  · exact (dualOutput_fst (prefixTuple source T) dQ i).symm
  · exact J_eq_dual (prefixTuple source T) dQ i

theorem joint_dual_operand (source : Program s k) (T : Fin r → AffineForm s k)
    (dQ : PrefixDirection r s k) (v : Fin t → DualNumber (Polynomials r)) (f df : AffineForm r t) :
    evaluateForm (fun i => liftValue (X i) 0)
      (fun i => liftScalar (prefixPullForm T f i) (jointFormDirection T f (dQ.2, df) i))
      (joinRegisters (dualRegisters source dQ.1) (movingReplay source T dQ ∘ v)) =
    movingReplay source T dQ
      (evaluateForm (fun i => liftValue (X i) 0) (fun i => liftScalar (f i) (df i)) v) := by
  rw [← jointPullForm_jet, evaluate_prefixPullForm, evaluateForm_map]
  congr 1
  · funext i
    exact (movingReplay_inputs source T dQ i).symm
  · funext i
    exact (movingSubstitution_scalar _ _ _ _).symm

theorem joint_dualRegisters (source : Program s k) (T : Fin r → AffineForm s k)
    (p : Program r t) (dQ : PrefixDirection r s k) (d : StageForms r t ℂ) :
    dualRegisters (replayProgram source T p) (jointStages T p (dQ, d)) =
      joinRegisters (dualRegisters source dQ.1)
        (movingReplay source T dQ ∘ dualRegisters p d) := by
  induction p with
  | empty => rfl
  | @push t p l h ih =>
    rw [replayProgram, dualRegisters_push, dualRegisters_push]
    dsimp only
    rw [jointStages_prefix, ih d.prefix, jointStages_last, joint_dual_operand, joint_dual_operand]
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [joinRegisters, Function.comp_apply, map_mul]
    · rfl

theorem joint_dualOutput (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) (dQ : PrefixDirection r s k) (dP : Direction r t ι) (i : ι) :
    dualOutput (replayTuple source T p) (jointDirection T p (dQ, dP)) i =
      movingReplay source T dQ (dualOutput p dP i) := by
  change evaluateForm _ (fun j => liftScalar (prefixPullForm T (p.readout i) j)
    (jointFormDirection T (p.readout i) (dQ.2, dP.2 i) j))
    (dualRegisters (replayProgram source T p.program) (jointStages T p.program (dQ, dP.1))) = _
  rw [joint_dualRegisters]
  exact joint_dual_operand source T dQ _ _ _

noncomputable def prefixResponse (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) : PrefixDirection r s k →ₗ[ℂ] (ι → Polynomials s) :=
  LinearMap.pi fun i =>
    (inputJacobian (prefixTuple source T).output (p.output i)).comp (J (prefixTuple source T))

noncomputable def targetResponse (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) : Direction r t ι →ₗ[ℂ] (ι → Polynomials s) :=
  (replayOutputMap source T).comp (J p)

theorem joint_J (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) (dQ : PrefixDirection r s k) (dP : Direction r t ι) :
    J (replayTuple source T p) (jointDirection T p (dQ, dP)) =
      prefixResponse source T p dQ + targetResponse source T p dP := by
  funext i
  rw [J_eq_dual, joint_dualOutput]
  change (aeval (fun j => liftValue ((prefixTuple source T).output j)
    (J (prefixTuple source T) dQ j)) (dualOutput p dP i).fst).snd +
      aeval (prefixTuple source T).output (dualOutput p dP i).snd = _
  rw [dualOutput_fst, inputJet_snd, ← J_eq_dual]
  rfl

theorem joint_J_square (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) :
    (J (replayTuple source T p)).comp (jointDirection T p) =
      (prefixResponse source T p).coprod (targetResponse source T p) := by
  apply LinearMap.ext
  rintro ⟨dQ, dP⟩
  exact joint_J source T p dQ dP

theorem jointForm_frozen (T : Fin r → AffineForm s k) (f df : AffineForm r t) :
    jointFormDirection T f (0, df) = prefixPullForm T df := by
  rw [jointFormDirection_apply]
  change prefixPullForm T df + prefixVariationLinear f 0 = _
  rw [map_zero, add_zero]

theorem jointStages_frozen (T : Fin r → AffineForm s k) (p : Program r t) (d : StageForms r t ℂ) :
    jointStages T p (0, d) = replayStageDirection T d := by
  induction p with
  | empty => rfl
  | @push t p l h ih =>
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change jointStages T (p.push l h) (0, d) (Fin.last (k + t)) =
        replayStageDirection T d (Fin.last (k + t))
      rw [jointStages_last, replayStageDirection_last]
      exact Prod.ext (jointForm_frozen T l _) (jointForm_frozen T h _)
    · change (jointStages T (p.push l h) (0, d)).prefix i =
        (replayStageDirection T d).prefix i
      rw [jointStages_prefix, replayStageDirection_prefix, ih]

theorem jointDirection_frozen (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) (d : Direction r t ι) :
    jointDirection T p (0, d) = replayDirection T d :=
  Prod.ext (jointStages_frozen T p.program d.1) (funext fun i => jointForm_frozen T (p.readout i) _)

theorem joint_J_frozen_prefix (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) (dP : Direction r t ι) :
    J (replayTuple source T p) (jointDirection T p (0, dP)) =
      J (replayTuple source T p) (replayDirection T dP) := by
  rw [joint_J, map_zero, zero_add]
  funext i
  exact (replay_J source T p dP i).symm

theorem joint_J_frozen_target (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) (dQ : PrefixDirection r s k) :
    J (replayTuple source T p) (jointDirection T p (dQ, 0)) = prefixResponse source T p dQ := by
  rw [joint_J, map_zero, add_zero]

end Incidence.ProductWitnessTangent
