module

public import CRT.Algebraic.Deformation.AffineTransport
public import CRT.Algebraic.Programs.FilteredSpans

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial TrivSqZeroExt
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms

/-- In actual register storage the replayed registers precede the frozen
prefix registers, since each new product is inserted at the head. -/
def joinRegisters {S : Type*} (w : Fin k → S) : {t : ℕ} → (Fin t → S) → Fin (k + t) → S
  | 0, _ => w
  | _t + 1, v => Fin.cons (v 0) (joinRegisters w (Fin.tail v))

theorem joinRegisters_sum_mul {S : Type*} [Semiring S]
    (w w' : Fin k → S) (v v' : Fin t → S) :
    ∑ j, joinRegisters w v j * joinRegisters w' v' j =
      (∑ j, v j * v' j) + ∑ j, w j * w' j := by
  induction t with
  | zero => simp [joinRegisters]
  | succ t ih =>
    simp only [Nat.add_succ, Fin.sum_univ_succ]
    simp only [joinRegisters, Fin.cons_zero, Fin.cons_succ]
    rw [ih (Fin.tail v) (Fin.tail v'), add_assoc]
    rfl

theorem joinRegisters_congr {S T : Type*} (f : S → T)
    (w : Fin k → S) (v : Fin t → S) :
    f ∘ joinRegisters w v = joinRegisters (f ∘ w) (f ∘ v) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext j
    refine Fin.cases rfl (fun j => ?_) j
    exact congrFun (ih (Fin.tail v)) j

theorem joinRegisters_map₂ {S S' T : Type*} (f : S → S' → T)
    (w : Fin k → S) (w' : Fin k → S') (v : Fin t → S) (v' : Fin t → S') :
    (fun j => f (joinRegisters w v j) (joinRegisters w' v' j)) =
      joinRegisters (fun j => f (w j) (w' j)) (fun j => f (v j) (v' j)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext j
    refine Fin.cases rfl (fun j => ?_) j
    exact congrFun (ih (Fin.tail v) (Fin.tail v')) j

/-- Pull an affine form through supplied affine readouts of the prefix.
Every target register coefficient is copied, including at zero slots. -/
def prefixPullForm {S : Type*} [Semiring S]
    (T : Fin r → Fin (1 + (s + k)) → S) (f : Fin (1 + (r + t)) → S) :
    Fin (1 + (s + (k + t))) → S :=
  Fin.addCases
    (fun _ => f (constantSlot r t) + ∑ i, f (inputSlot t i) * T i (constantSlot s k))
    (Fin.addCases (fun j => ∑ i, f (inputSlot t i) * T i (inputSlot k j))
      (joinRegisters (fun j => ∑ i, f (inputSlot t i) * T i (registerSlot j))
        (fun j => f (registerSlot j))))

theorem evaluate_prefixPullForm {S : Type*} [Semiring S]
    (T : Fin r → Fin (1 + (s + k)) → S) (x : Fin s → S)
    (w : Fin k → S) (v : Fin t → S) (f : Fin (1 + (r + t)) → S) :
    evaluateForm x (prefixPullForm T f) (joinRegisters w v) =
      evaluateForm (fun i => evaluateForm x (T i) w) f v := by
  simp only [evaluateForm_slots, prefixPullForm, constantSlot, inputSlot, registerSlot,
    Fin.addCases_left, Fin.addCases_right]
  rw [joinRegisters_sum_mul]
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have hx : (∑ j : Fin s, ∑ i : Fin r, f (inputSlot t i) * (T i (inputSlot k j) * x j)) =
      ∑ i : Fin r, ∑ j : Fin s, f (inputSlot t i) * (T i (inputSlot k j) * x j) :=
    Finset.sum_comm
  have hw : (∑ j : Fin k, ∑ i : Fin r, f (inputSlot t i) * (T i (registerSlot j) * w j)) =
      ∑ i : Fin r, ∑ j : Fin k, f (inputSlot t i) * (T i (registerSlot j) * w j) :=
    Finset.sum_comm
  simp only [inputSlot, registerSlot] at hx hw
  rw [hx, hw]
  ac_rfl

def prefixPullFormLinear (T : Fin r → AffineForm s k) :
    AffineForm r t →ₗ[ℂ] AffineForm s (k + t) where
  toFun := prefixPullForm T
  map_add' f g := by
    funext j
    refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (fun i => ?_)) j
    · simp [prefixPullForm, add_mul, Finset.sum_add_distrib]
      abel
    · simp [prefixPullForm, add_mul, Finset.sum_add_distrib]
    · simp only [prefixPullForm, registerSlot, Fin.addCases_right, Pi.add_apply, add_mul,
        Finset.sum_add_distrib]
      symm
      exact congrFun (joinRegisters_map₂ (· + ·) _ _ _ _) i
  map_smul' c f := by
    funext j
    refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (fun i => ?_)) j
    · simp [prefixPullForm, mul_assoc, mul_add, Finset.mul_sum, smul_eq_mul]
    · simp [prefixPullForm, mul_assoc, Finset.mul_sum, smul_eq_mul]
    · simp only [prefixPullForm, registerSlot, Fin.addCases_right, Pi.smul_apply, smul_eq_mul,
        mul_assoc, ← Finset.mul_sum]
      symm
      exact congrFun (joinRegisters_congr (c * ·) _ _) i

def replayProgram (source : Program s k) (T : Fin r → AffineForm s k) :
    Program r t → Program s (k + t)
  | .empty => source
  | .push p l h => (replayProgram source T p).push (prefixPullForm T l) (prefixPullForm T h)

theorem replay_prefix (source : Program s k) (T : Fin r → AffineForm s k)
    (p : Program r t) : FilteredProductSpans.Prefix source (replayProgram source T p) := by
  induction p with
  | empty => exact .refl
  | push p l h ih => exact ih.push _ _

def replayTuple (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) : TupleProgram s (k + t) ι :=
  ⟨replayProgram source T p.program, fun i => prefixPullForm T (p.readout i)⟩

noncomputable def replaySubstitution (source : Program s k) (T : Fin r → AffineForm s k) :
    Polynomials r →ₐ[ℂ] Polynomials s :=
  aeval (fun i => source.output (T i))

/-- The coefficient direction has zero prefix and transports all later
operand coefficients via the same fixed readout substitution. -/
def replayStageDirection (T : Fin r → AffineForm s k) :
    {t : ℕ} → StageForms r t ℂ → StageForms s (k + t) ℂ
  | 0, _ => 0
  | t + 1, d =>
    Fin.lastCases (prefixPullForm T (d (Fin.last t)).1, prefixPullForm T (d (Fin.last t)).2)
      (replayStageDirection T d.prefix)

theorem replayStageDirection_last (T : Fin r → AffineForm s k)
    (d : StageForms r (t + 1) ℂ) :
    replayStageDirection T d (Fin.last (k + t)) =
      (prefixPullForm T (d (Fin.last t)).1, prefixPullForm T (d (Fin.last t)).2) :=
  by simp [replayStageDirection]

theorem replayStageDirection_prefix (T : Fin r → AffineForm s k)
    (d : StageForms r (t + 1) ℂ) :
    (replayStageDirection T d).prefix = replayStageDirection T d.prefix := by
  funext j
  simp [StageForms.prefix, replayStageDirection]

theorem replayStageDirection_add (T : Fin r → AffineForm s k)
    (d e : StageForms r t ℂ) :
    replayStageDirection T (d + e) = replayStageDirection T d + replayStageDirection T e := by
  induction t with
  | zero => simp [replayStageDirection]
  | succ t ih =>
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · change replayStageDirection T (d + e) (Fin.last (k + t)) =
        replayStageDirection T d (Fin.last (k + t)) + replayStageDirection T e (Fin.last (k + t))
      rw [replayStageDirection_last, replayStageDirection_last, replayStageDirection_last]
      exact Prod.ext ((prefixPullFormLinear T).map_add _ _)
        ((prefixPullFormLinear T).map_add _ _)
    · change (replayStageDirection T (d + e)).prefix j =
        (replayStageDirection T d).prefix j + (replayStageDirection T e).prefix j
      rw [replayStageDirection_prefix, replayStageDirection_prefix, replayStageDirection_prefix]
      exact congrFun (ih d.prefix e.prefix) j

theorem replayStageDirection_smul (T : Fin r → AffineForm s k)
    (c : ℂ) (d : StageForms r t ℂ) :
    replayStageDirection T (c • d) = c • replayStageDirection T d := by
  induction t with
  | zero => simp [replayStageDirection]
  | succ t ih =>
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · change replayStageDirection T (c • d) (Fin.last (k + t)) =
        c • replayStageDirection T d (Fin.last (k + t))
      rw [replayStageDirection_last, replayStageDirection_last]
      exact Prod.ext ((prefixPullFormLinear T).map_smul c _)
        ((prefixPullFormLinear T).map_smul c _)
    · change (replayStageDirection T (c • d)).prefix j =
        c • (replayStageDirection T d).prefix j
      rw [replayStageDirection_prefix, replayStageDirection_prefix]
      exact congrFun (ih d.prefix) j

def replayDirection (T : Fin r → AffineForm s k) :
    Direction r t ι →ₗ[ℂ] Direction s (k + t) ι where
  toFun d := (replayStageDirection T d.1, fun i => prefixPullForm T (d.2 i))
  map_add' d e := Prod.ext (replayStageDirection_add T d.1 e.1)
    (funext fun i => (prefixPullFormLinear T).map_add (d.2 i) (e.2 i))
  map_smul' c d := Prod.ext (replayStageDirection_smul T c d.1)
    (funext fun i => (prefixPullFormLinear T).map_smul c (d.2 i))

theorem prefixPullForm_jet (T : Fin r → AffineForm s k) (f df : AffineForm r t) :
    prefixPullForm (fun i j => fixedScalar s (T i j)) (fun i => liftScalar (f i) (df i)) =
      fun i => liftScalar (prefixPullForm T f i) (prefixPullForm T df i) := by
  funext i
  refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (fun i => ?_)) i
  · simp only [prefixPullForm, Fin.addCases_left, jetRightMul, jetSum, jetAdd]
  · simp only [prefixPullForm, Fin.addCases_left, Fin.addCases_right, jetRightMul, jetSum]
  · simp only [prefixPullForm, Fin.addCases_right, jetRightMul, jetSum]
    exact congrFun (joinRegisters_map₂ (fun a b => liftScalar (r := s) a b) _ _ _ _).symm i

theorem fixed_dualRegisters (source : Program s k) :
    dualRegisters source 0 = fun j => liftValue (source.registers j) 0 := by
  funext j
  apply TrivSqZeroExt.ext
  · exact congrFun (dualRegisters_fst source 0) j
  · have h := congrFun (registerDerivative_eq_dual source (0 : StageForms s k ℂ)) j
    rw [map_zero] at h
    exact h.symm

theorem fixed_prefix_readout (source : Program s k) (f : AffineForm s k) :
    evaluateForm (fun i => liftValue (X i) 0) (fun i => fixedScalar s (f i))
      (fun j => liftValue (source.registers j) 0) = liftValue (source.output f) 0 := by
  rw [← fixed_dualRegisters]
  have h := dualOutput_fst (⟨source, fun _ : Unit => f⟩ : TupleProgram s k Unit) 0 ()
  have h' := J_eq_dual (⟨source, fun _ : Unit => f⟩ : TupleProgram s k Unit) 0 ()
  rw [map_zero] at h'
  change (evaluateForm _ (fun i => liftScalar (f i) 0) (dualRegisters source 0)).fst =
    source.output f at h
  change 0 = (evaluateForm _ (fun i => liftScalar (f i) 0) (dualRegisters source 0)).snd at h'
  have hf : (fun i => fixedScalar s (f i)) = (fun i => liftScalar (r := s) (f i) 0) := by
    funext i
    apply TrivSqZeroExt.ext
    · rfl
    · exact (map_zero C).symm
  rw [hf]
  exact TrivSqZeroExt.ext h h'.symm

theorem replay_dual_operand (source : Program s k) (T : Fin r → AffineForm s k)
    (v : Fin t → DualNumber (Polynomials r)) (f df : AffineForm r t) :
    evaluateForm (fun i => liftValue (X i) 0)
      (fun i => liftScalar (prefixPullForm T f i) (prefixPullForm T df i))
      (joinRegisters (fun j => liftValue (source.registers j) 0)
        (mapDual (replaySubstitution source T).toRingHom ∘ v)) =
    mapDual (replaySubstitution source T).toRingHom
      (evaluateForm (fun i => liftValue (X i) 0) (fun i => liftScalar (f i) (df i)) v) := by
  rw [← prefixPullForm_jet, evaluate_prefixPullForm, evaluateForm_map]
  congr 1
  · funext i
    rw [fixed_prefix_readout]
    apply TrivSqZeroExt.ext
    · change source.output (T i) = replaySubstitution source T (X i)
      simp [replaySubstitution]
    · exact (map_zero (replaySubstitution source T)).symm
  · funext i
    apply TrivSqZeroExt.ext
    · change C (f i) = replaySubstitution source T (C (f i))
      simp [replaySubstitution]
    · change C (df i) = replaySubstitution source T (C (df i))
      simp [replaySubstitution]

theorem replay_dualRegisters (source : Program s k) (T : Fin r → AffineForm s k)
    (p : Program r t) (d : StageForms r t ℂ) :
    dualRegisters (replayProgram source T p) (replayStageDirection T d) =
      joinRegisters (fun j => liftValue (source.registers j) 0)
        (mapDual (replaySubstitution source T).toRingHom ∘ dualRegisters p d) := by
  induction p with
  | empty => exact fixed_dualRegisters source
  | @push t p l h ih =>
    rw [replayProgram, dualRegisters_push, dualRegisters_push]
    dsimp only
    rw [replayStageDirection_prefix, ih d.prefix, replayStageDirection_last]
    rw [replay_dual_operand, replay_dual_operand]
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [joinRegisters, Function.comp_apply, map_mul]
    · rfl

theorem replay_dualOutput (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) (d : Direction r t ι) (i : ι) :
    dualOutput (replayTuple source T p) (replayDirection T d) i =
      mapDual (replaySubstitution source T).toRingHom (dualOutput p d i) := by
  change evaluateForm _ (fun j => liftScalar (prefixPullForm T (p.readout i) j)
    (prefixPullForm T (d.2 i) j)) (dualRegisters (replayProgram source T p.program)
      (replayStageDirection T d.1)) = _
  rw [replay_dualRegisters]
  exact replay_dual_operand source T _ _ _

theorem replay_output (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) (i : ι) :
    (replayTuple source T p).output i = replaySubstitution source T (p.output i) := by
  have h := congrArg TrivSqZeroExt.fst (replay_dualOutput source T p 0 i)
  rw [dualOutput_fst] at h
  change _ = replaySubstitution source T ((dualOutput p 0 i).fst) at h
  rwa [dualOutput_fst] at h

/-- The explicit indexed replay has the span conclusion of the older
existential substitution result, with the supplied forms fixed. -/
theorem replay_span (source : Program s k) (T : Fin r → AffineForm s k)
    (p : Program r t) :
    source.span ≤ (replayProgram source T p).span ∧
      ∀ f ∈ p.span, replaySubstitution source T f ∈ (replayProgram source T p).span := by
  refine ⟨(replay_prefix source T p).span_le, ?_⟩
  intro f hf
  obtain ⟨g, rfl⟩ := (p.mem_span_iff f).mp hf
  have h := replay_output source T (⟨p, fun _ : Unit => g⟩ : TupleProgram r t Unit) ()
  change (replayProgram source T p).output (prefixPullForm T g) =
    replaySubstitution source T (p.output g) at h
  rw [← h]
  exact ((replayProgram source T p).mem_span_iff _).mpr ⟨_, rfl⟩

theorem replay_J (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) (d : Direction r t ι) (i : ι) :
    J (replayTuple source T p) (replayDirection T d) i = replaySubstitution source T (J p d i) := by
  rw [J_eq_dual, J_eq_dual, replay_dualOutput]
  rfl

theorem replay_registers (source : Program s k) (T : Fin r → AffineForm s k)
    (p : Program r t) :
    (replayProgram source T p).registers =
      joinRegisters source.registers (replaySubstitution source T ∘ p.registers) := by
  have h := congrArg (fun v => TrivSqZeroExt.fst ∘ v) (replay_dualRegisters source T p 0)
  change (fun j => (dualRegisters (replayProgram source T p) (replayStageDirection T 0) j).fst) =
    _ at h
  rw [dualRegisters_fst, joinRegisters_congr] at h
  rw [h]
  congr 1
  funext j
  change replaySubstitution source T ((dualRegisters p 0 j).fst) = _
  rw [show (dualRegisters p 0 j).fst = p.registers j from congrFun (dualRegisters_fst p 0) j]
  rfl

noncomputable def replayOutputMap (source : Program s k) (T : Fin r → AffineForm s k) :
    (ι → Polynomials r) →ₗ[ℂ] (ι → Polynomials s) :=
  LinearMap.pi fun i => (replaySubstitution source T).toLinearMap.comp (LinearMap.proj i)

theorem replay_J_square (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) :
    (J (replayTuple source T p)).comp (replayDirection T) =
      (replayOutputMap source T).comp (J p) :=
  LinearMap.ext fun d => funext fun i => replay_J source T p d i

theorem replayDirection_mem_ker (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) {d : Direction r t ι} (hd : d ∈ LinearMap.ker (J p)) :
    replayDirection T d ∈ LinearMap.ker (J (replayTuple source T p)) := by
  rw [LinearMap.mem_ker] at hd ⊢
  have h := DFunLike.congr_fun (replay_J_square source T p) d
  change J (replayTuple source T p) (replayDirection T d) = replayOutputMap source T (J p d) at h
  rw [h, hd, map_zero]

noncomputable def replayObstruction (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) : ObstructionSpace p →ₗ[ℂ] ObstructionSpace (replayTuple source T p) :=
  (LinearMap.range (J p)).liftQ
    ((LinearMap.range (J (replayTuple source T p))).mkQ.comp (replayOutputMap source T)) (by
      rintro _ ⟨d, rfl⟩
      apply LinearMap.mem_ker.mpr
      change Submodule.Quotient.mk (replayOutputMap source T (J p d)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨replayDirection T d, DFunLike.congr_fun (replay_J_square source T p) d⟩)

theorem replayObstruction_apply (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) (v : ι → Polynomials r) :
    replayObstruction source T p (obstruction p v) =
      obstruction (replayTuple source T p) (replayOutputMap source T v) := rfl

theorem replayDirection_ker_iff (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) (hT : Function.Injective (replaySubstitution source T))
    (d : Direction r t ι) :
    replayDirection T d ∈ LinearMap.ker (J (replayTuple source T p)) ↔ d ∈ LinearMap.ker (J p) := by
  refine ⟨fun hd => ?_, replayDirection_mem_ker source T p⟩
  rw [LinearMap.mem_ker] at hd ⊢
  funext i
  have h := congrFun hd i
  rw [replay_J] at h
  apply hT
  change replaySubstitution source T (J p d i) = 0 at h
  rw [show (0 : ι → Polynomials r) i = 0 from rfl, map_zero]
  exact h

theorem replay_liftable (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) {v : ι → Polynomials r} (hv : v ∈ LinearMap.range (J p)) :
    ∃ d : Direction r t ι, J (replayTuple source T p) (replayDirection T d) =
      replayOutputMap source T v := by
  obtain ⟨d, rfl⟩ := hv
  exact ⟨d, DFunLike.congr_fun (replay_J_square source T p) d⟩

theorem replay_restricted_liftable_iff (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) (hT : Function.Injective (replaySubstitution source T))
    (v : ι → Polynomials r) :
    (∃ d : Direction r t ι, J (replayTuple source T p) (replayDirection T d) =
      replayOutputMap source T v) ↔ v ∈ LinearMap.range (J p) := by
  refine ⟨?_, replay_liftable source T p⟩
  rintro ⟨d, hd⟩
  refine ⟨d, funext fun i => hT ?_⟩
  have h := congrFun hd i
  rw [replay_J] at h
  exact h

end Incidence.ProductWitnessTangent
