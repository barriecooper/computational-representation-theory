module

public import Incidence.ProductWitnessControls

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial TrivSqZeroExt
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open scoped BigOperators

/-- Fixed affine images of the old input coordinates. -/
structure AffineCoordinates (r s : ℕ) (S : Type*) where
  constant : Fin r → S
  linear : Fin r → Fin s → S

def AffineCoordinates.map (T : AffineCoordinates r s S) (φ : S → T') :
    AffineCoordinates r s T' :=
  ⟨φ ∘ T.constant, fun i j => φ (T.linear i j)⟩

def AffineCoordinates.values [Semiring S] (T : AffineCoordinates r s S) (x : Fin s → S) :
    Fin r → S :=
  fun i => T.constant i + ∑ j, T.linear i j * x j

def constantSlot (r t : ℕ) : Fin (1 + (r + t)) := Fin.castAdd (r + t) 0

/-- Substitute coordinates in one affine operand or readout. The earlier
register slots retain their coefficients and order. -/
def AffineCoordinates.pullForm [Semiring S] (T : AffineCoordinates r s S)
    (f : Fin (1 + (r + t)) → S) : Fin (1 + (s + t)) → S :=
  Fin.addCases
    (fun _ => f (constantSlot r t) + ∑ i, f (inputSlot t i) * T.constant i)
    (Fin.addCases (fun j => ∑ i, f (inputSlot t i) * T.linear i j)
      (fun j => f (registerSlot j)))

private theorem evaluateForm_slots [Semiring S] (x : Fin r → S)
    (f : Fin (1 + (r + t)) → S) (v : Fin t → S) :
    evaluateForm x f v =
      f (constantSlot r t) + (∑ i, f (inputSlot t i) * x i) + ∑ j, f (registerSlot j) * v j := by
  simp [evaluateForm, valueBasis, Fin.sum_univ_add, constantSlot, inputSlot, registerSlot, add_assoc]

theorem AffineCoordinates.evaluate_pullForm [Semiring S] (T : AffineCoordinates r s S)
    (x : Fin s → S) (f : Fin (1 + (r + t)) → S) (v : Fin t → S) :
    evaluateForm x (T.pullForm f) v = evaluateForm (T.values x) f v := by
  rw [evaluateForm_slots, evaluateForm_slots]
  simp only [pullForm, values, constantSlot, inputSlot, registerSlot, Fin.addCases_left,
    Fin.addCases_right, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp [add_assoc]

def AffineCoordinates.pullStages [Semiring S] (T : AffineCoordinates r s S) (f : StageForms r t S) :
    StageForms s t S :=
  fun i => (T.pullForm (f i).1, T.pullForm (f i).2)

theorem AffineCoordinates.evaluate_pullStages [Semiring S] (T : AffineCoordinates r s S)
    (x : Fin s → S) (f : StageForms r t S) :
    evaluateStages x (T.pullStages f) = evaluateStages (T.values x) f := by
  induction t with
  | zero => funext i; exact i.elim0
  | succ t ih =>
    have he : (T.pullStages f).prefix = T.pullStages f.prefix := rfl
    simp only [evaluateStages, he, ih f.prefix, pullStages, evaluate_pullForm]

theorem AffineCoordinates.map_pullForm [Semiring S] [Semiring T']
    (T : AffineCoordinates r s S) (φ : S →+* T') (f : Fin (1 + (r + t)) → S) :
    φ ∘ T.pullForm f = (T.map φ).pullForm (φ ∘ f) := by
  funext j
  refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (fun _ => ?_)) j
  all_goals simp [pullForm, map, map_sum]

def AffineCoordinates.pullFormLinear (T : AffineCoordinates r s ℂ) :
    AffineForm r t →ₗ[ℂ] AffineForm s t where
  toFun := T.pullForm
  map_add' f g := by
    funext j
    refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (fun _ => ?_)) j
    · simp [pullForm, add_mul, Finset.sum_add_distrib]
      abel
    · simp [pullForm, add_mul, Finset.sum_add_distrib]
    · simp [pullForm]
  map_smul' c f := by
    funext j
    refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (fun _ => ?_)) j
    all_goals simp [pullForm, mul_assoc, mul_add, Finset.mul_sum, smul_eq_mul]

def AffineCoordinates.pullProgram (T : AffineCoordinates r s ℂ) : Program r t → Program s t
  | .empty => .empty
  | .push p l h => (T.pullProgram p).push (T.pullForm l) (T.pullForm h)

def AffineCoordinates.pullTuple (T : AffineCoordinates r s ℂ) (p : TupleProgram r t ι) :
    TupleProgram s t ι :=
  ⟨T.pullProgram p.program, fun i => T.pullForm (p.readout i)⟩

def AffineCoordinates.pullDirection (T : AffineCoordinates r s ℂ) :
    Direction r t ι →ₗ[ℂ] Direction s t ι :=
  ((LinearMap.pi fun j =>
    (T.pullFormLinear.prodMap T.pullFormLinear).comp (LinearMap.proj j)).comp (LinearMap.fst ℂ _ _)).prod
    ((LinearMap.pi fun i => T.pullFormLinear.comp (LinearMap.proj i)).comp (LinearMap.snd ℂ _ _))

theorem AffineCoordinates.operands_pullProgram (T : AffineCoordinates r s ℂ) (p : Program r t) :
    operands (T.pullProgram p) = T.pullStages (operands p) := by
  induction p with
  | empty => funext j; exact j.elim0
  | @push n p l h ih =>
    funext j
    refine Fin.lastCases ?_ (fun _ => ?_) j
    · simp [pullProgram, operands, pullStages]
    · simp [pullProgram, operands, pullStages, ih]

/-- The substituted polynomial, with the same ground field and fixed
coordinate coefficients. -/
noncomputable def AffineCoordinates.substitution (T : AffineCoordinates r s ℂ) :
    Polynomials r →ₐ[ℂ] Polynomials s :=
  aeval ((T.map (C : ℂ →+* Polynomials s)).values X)

private noncomputable def fixedScalar (s : ℕ) : ℂ →+* DualNumber (Polynomials s) :=
  (TrivSqZeroExt.inlHom _ _).comp C

private theorem fixedScalar_apply (s : ℕ) (a : ℂ) :
    fixedScalar s a = liftScalar a 0 := by
  apply TrivSqZeroExt.ext
  · rfl
  · change 0 = C (0 : ℂ)
    rw [map_zero]

private theorem jetRightMul (a da b : ℂ) :
    (liftScalar (r := s) a da) * fixedScalar s b = liftScalar (a * b) (da * b) := by
  apply TrivSqZeroExt.ext
  · change C a * C b = C (a * b)
    rw [map_mul]
  · rw [DualNumber.snd_mul]
    change C a * 0 + C da * C b = C (da * b)
    rw [mul_zero, zero_add, map_mul]

private theorem jetSum {ι : Type*} (f g : ι → ℂ) (I : Finset ι) :
    (∑ i ∈ I, liftScalar (r := s) (f i) (g i)) =
      liftScalar (∑ i ∈ I, f i) (∑ i ∈ I, g i) := by
  apply TrivSqZeroExt.ext
  · rw [fst_sum]
    exact (map_sum C _ _).symm
  · rw [snd_sum]
    exact (map_sum C _ _).symm

private theorem jetAdd (a b da db : ℂ) :
    liftScalar (r := s) a da + liftScalar b db = liftScalar (a + b) (da + db) := by
  apply TrivSqZeroExt.ext <;> exact (map_add C _ _).symm

private theorem pullForm_jet (T : AffineCoordinates r s ℂ) (f df : AffineForm r t) :
    (T.map (fixedScalar s)).pullForm (fun i => liftScalar (f i) (df i)) =
      fun i => liftScalar (T.pullForm f i) (T.pullForm df i) := by
  funext j
  refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (fun _ => ?_)) j
  all_goals simp only [AffineCoordinates.pullForm, AffineCoordinates.map, Fin.addCases_left,
    Fin.addCases_right, Function.comp_apply, jetRightMul, jetSum, jetAdd]

/-- Fixed affine coordinate replay holds on the actual dual-number evaluator. -/
noncomputable def mapDual (φ : Polynomials r →+* Polynomials s) :
    DualNumber (Polynomials r) →+* DualNumber (Polynomials s) where
  toFun p := liftValue (φ p.fst) (φ p.snd)
  map_zero' := by apply TrivSqZeroExt.ext <;> exact map_zero φ
  map_one' := by apply TrivSqZeroExt.ext; exact map_one φ; exact map_zero φ
  map_add' a b := by apply TrivSqZeroExt.ext <;> exact map_add φ _ _
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · exact map_mul φ _ _
    · change φ (a.fst * b.snd + a.snd * b.fst) =
        φ a.fst * φ b.snd + φ a.snd * φ b.fst
      simp

private theorem mapDual_scalar (T : AffineCoordinates r s ℂ) (a b : ℂ) :
    mapDual T.substitution.toRingHom (liftScalar a b) = liftScalar a b := by
  apply TrivSqZeroExt.ext
  · change T.substitution (C a) = C a
    apply aeval_C
  · change T.substitution (C b) = C b
    apply aeval_C

private theorem mapDual_input (T : AffineCoordinates r s ℂ) :
    (mapDual T.substitution.toRingHom ∘ fun i => liftValue (X i) 0) =
      (T.map (fixedScalar s)).values (fun i => liftValue (X i) 0) := by
  funext i
  apply TrivSqZeroExt.ext
  · change T.substitution (X i) = _
    rw [AffineCoordinates.substitution, aeval_X]
    unfold AffineCoordinates.values AffineCoordinates.map
    rw [fst_add, fst_sum]
    rfl
  · change T.substitution 0 = _
    unfold AffineCoordinates.values AffineCoordinates.map
    rw [map_zero, snd_add, snd_sum]
    simp only [Function.comp_apply, fixedScalar_apply, DualNumber.snd_mul]
    have h (j : Fin s) : (liftScalar (r := s) (T.linear i j) 0).fst *
        (liftValue (X j) 0).snd + (liftScalar (T.linear i j) 0).snd *
        (liftValue (X j) 0).fst = 0 := by
      change C (T.linear i j) * 0 + C 0 * X j = 0
      simp
    rw [Finset.sum_eq_zero (fun j _ => h j), add_zero]
    exact (map_zero C).symm

theorem AffineCoordinates.dualOutput_pull (T : AffineCoordinates r s ℂ)
    (p : TupleProgram r t ι) (d : Direction r t ι) (i : ι) :
    dualOutput (T.pullTuple p) (T.pullDirection d) i =
      mapDual T.substitution.toRingHom (dualOutput p d i) := by
  let φ := mapDual T.substitution.toRingHom
  have hφ : ∀ {n : ℕ} (f df : AffineForm r n), (φ ∘ fun k => liftScalar (f k) (df k)) =
      fun k => liftScalar (f k) (df k) := by
    intro n f df
    funext k
    exact mapDual_scalar T _ _
  have hs : (T.map (fixedScalar s)).pullStages
      (fun j => (φ ∘ (dualForms p.program d.1 j).1, φ ∘ (dualForms p.program d.1 j).2)) =
      dualForms (T.pullProgram p.program) (T.pullDirection d).1 := by
    funext j
    change ((T.map (fixedScalar s)).pullForm _, (T.map (fixedScalar s)).pullForm _) = _
    simp only [dualForms, hφ, pullForm_jet, operands_pullProgram]
    rfl
  change dualOutput (T.pullTuple p) (T.pullDirection d) i =
    φ (evaluateForm (fun k => liftValue (X k) 0) (fun k => liftScalar (p.readout i k) (d.2 i k))
      (dualRegisters p.program d.1))
  rw [evaluateForm_map, mapDual_input, hφ, ← evaluate_pullForm, pullForm_jet]
  have hr : φ ∘ dualRegisters p.program d.1 = dualRegisters (T.pullProgram p.program) (T.pullDirection d).1 := by
    unfold dualRegisters
    change (fun j => φ (evaluateStages _ _ j)) = _
    rw [evaluateStages_map, mapDual_input, ← evaluate_pullStages, hs]
  rw [hr]
  rfl

theorem AffineCoordinates.output_pull (T : AffineCoordinates r s ℂ) (p : TupleProgram r t ι) (i : ι) :
    (T.pullTuple p).output i = T.substitution (p.output i) := by
  have h := congrArg TrivSqZeroExt.fst (T.dualOutput_pull p 0 i)
  rw [dualOutput_fst] at h
  change (T.pullTuple p).output i = T.substitution ((dualOutput p 0 i).fst) at h
  rwa [dualOutput_fst] at h

theorem AffineCoordinates.J_pull (T : AffineCoordinates r s ℂ)
    (p : TupleProgram r t ι) (d : Direction r t ι) (i : ι) :
    J (T.pullTuple p) (T.pullDirection d) i = T.substitution (J p d i) := by
  rw [J_eq_dual, J_eq_dual, dualOutput_pull]
  rfl

noncomputable def AffineCoordinates.pullOutput (T : AffineCoordinates r s ℂ) :
    (ι → Polynomials r) →ₗ[ℂ] (ι → Polynomials s) :=
  LinearMap.pi fun i => T.substitution.toLinearMap.comp (LinearMap.proj i)

theorem AffineCoordinates.J_pull_square (T : AffineCoordinates r s ℂ) (p : TupleProgram r t ι) :
    (J (T.pullTuple p)).comp T.pullDirection =
      T.pullOutput.comp (J p) := by
  apply LinearMap.ext
  intro d
  exact funext fun i => T.J_pull p d i

theorem AffineCoordinates.pullDirection_mem_ker (T : AffineCoordinates r s ℂ) (p : TupleProgram r t ι)
    {d : Direction r t ι} (hd : d ∈ LinearMap.ker (J p)) :
    T.pullDirection d ∈ LinearMap.ker (J (T.pullTuple p)) := by
  rw [LinearMap.mem_ker] at hd ⊢
  have h := DFunLike.congr_fun (T.J_pull_square p) d
  change J (T.pullTuple p) (T.pullDirection d) = T.pullOutput (J p d) at h
  rw [h, hd, map_zero]

noncomputable def AffineCoordinates.pullObstruction (T : AffineCoordinates r s ℂ)
    (p : TupleProgram r t ι) : ObstructionSpace p →ₗ[ℂ] ObstructionSpace (T.pullTuple p) :=
  (LinearMap.range (J p)).liftQ
    ((LinearMap.range (J (T.pullTuple p))).mkQ.comp T.pullOutput) (by
      rintro _ ⟨d, rfl⟩
      apply LinearMap.mem_ker.mpr
      change Submodule.Quotient.mk (T.pullOutput (J p d)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨T.pullDirection d, DFunLike.congr_fun (T.J_pull_square p) d⟩)

theorem AffineCoordinates.pullObstruction_apply (T : AffineCoordinates r s ℂ)
    (p : TupleProgram r t ι) (v : ι → Polynomials r) :
    T.pullObstruction p (obstruction p v) = obstruction (T.pullTuple p) (T.pullOutput v) :=
  rfl

end Incidence.ProductWitnessTangent
