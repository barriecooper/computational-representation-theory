module

public import CRT.Algebraic.Geometry.ProjectivePrograms
public import Mathlib.Algebra.DualNumber

/-!
# Differentiating marked product programs

The map `J` propagates coefficient changes through shared registers and
the final readouts. `J_eq_dual` compares it with dual-number evaluation.
-/

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial TrivSqZeroExt
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open scoped BigOperators

/-- Coefficient slots follow the chronological stages of the indexed program. -/
abbrev StageForms (r t : ℕ) (S : Type*) :=
  (j : Fin t) → (Fin (1 + (r + j.val)) → S) × (Fin (1 + (r + j.val)) → S)

/-- A simultaneous variation of all stage operands and output readouts. -/
abbrev Direction (r t : ℕ) (ι : Type) := StageForms r t ℂ × (ι → AffineForm r t)

theorem direction_finite (r t : ℕ) (ι : Type) [Finite ι] :
    Module.Finite ℂ (Direction r t ι) :=
  inferInstance

def StageForms.prefix (c : StageForms r (t + 1) S) : StageForms r t S :=
  fun j => c j.castSucc

def operands : Program r t → StageForms r t ℂ
  | .empty => fun j => j.elim0
  | .push p l h => Fin.lastCases (l, h) (operands p)

def valueBasis {S : Type*} [One S] (x : Fin r → S) (v : Fin t → S) :
    Fin (1 + (r + t)) → S :=
  Fin.addCases (fun _ => 1) (Fin.addCases x v)

def evaluateForm {S : Type*} [Semiring S] (x : Fin r → S)
    (c : Fin (1 + (r + t)) → S) (v : Fin t → S) : S :=
  ∑ i, c i * valueBasis x v i

/-- This is the shared program interpreter with the same basis order and
newest-register-first storage as `Program.registers`. -/
def evaluateStages {S : Type*} [Semiring S] (x : Fin r → S) :
    {t : ℕ} → StageForms r t S → Fin t → S
  | 0, _ => Fin.elim0
  | t + 1, c =>
    let v := evaluateStages x c.prefix
    let f := c (Fin.last t)
    Fin.cons (evaluateForm x f.1 v * evaluateForm x f.2 v) v

theorem evaluateForm_map {S T : Type*} [Semiring S] [Semiring T] (φ : S →+* T)
    (x : Fin r → S) (c : Fin (1 + (r + t)) → S) (v : Fin t → S) :
    φ (evaluateForm x c v) = evaluateForm (φ ∘ x) (φ ∘ c) (φ ∘ v) := by
  rw [evaluateForm, map_sum, evaluateForm]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  congr 1
  refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (fun _ => ?_)) i
  · simp [valueBasis]
  · simp [valueBasis]
  · simp [valueBasis]

theorem evaluateStages_map {S T : Type*} [Semiring S] [Semiring T] (φ : S →+* T)
    (x : Fin r → S) (c : StageForms r t S) :
    (fun i => φ (evaluateStages x c i)) =
      evaluateStages (φ ∘ x) (fun j => (φ ∘ (c j).1, φ ∘ (c j).2)) := by
  induction t with
  | zero => funext i; exact i.elim0
  | succ t ih =>
    have he := ih c.prefix
    funext j
    refine Fin.cases ?_ (fun i => congrFun he i) j
    simp only [evaluateStages, Fin.cons_zero, map_mul, evaluateForm_map]
    exact congrArg (fun v : Fin t → T =>
      evaluateForm (φ ∘ x) (φ ∘ (c (Fin.last t)).1) v *
        evaluateForm (φ ∘ x) (φ ∘ (c (Fin.last t)).2) v) he

theorem evaluateForm_baseline (c : AffineForm r t) (v : Fin t → Polynomials r) :
    evaluateForm X (fun i => C (c i)) v = c.eval v := by
  unfold evaluateForm AffineForm.eval
  simp only [MvPolynomial.smul_eq_C_mul]
  rfl

noncomputable def liftScalar (a da : ℂ) : DualNumber (Polynomials r) := ⟨C a, C da⟩

def liftValue (p dp : Polynomials r) : DualNumber (Polynomials r) := ⟨p, dp⟩

noncomputable def dualForms (p : Program r t) (d : StageForms r t ℂ) :
    StageForms r t (DualNumber (Polynomials r)) :=
  fun j =>
    (fun i => liftScalar ((operands p j).1 i) ((d j).1 i),
     fun i => liftScalar ((operands p j).2 i) ((d j).2 i))

noncomputable def dualRegisters (p : Program r t) (d : StageForms r t ℂ) :
    Fin t → DualNumber (Polynomials r) :=
  evaluateStages (fun i => liftValue (X i) 0) (dualForms p d)

noncomputable def dualOutput (p : TupleProgram r t ι) (d : Direction r t ι) (i : ι) :
    DualNumber (Polynomials r) :=
  evaluateForm (fun i => liftValue (X i) 0)
    (fun j => liftScalar (p.readout i j) (d.2 i j)) (dualRegisters p.program d.1)

noncomputable def tangentBasis (v : Fin t → Polynomials r) : Fin (1 + (r + t)) → Polynomials r :=
  Fin.addCases (fun _ => 0) (Fin.addCases (fun _ => 0) v)

/-- Add the direct coefficient change and the propagated register change. -/
noncomputable def formVariation (f df : AffineForm r t) (v dv : Fin t → Polynomials r) :
    Polynomials r :=
  df.eval v + ∑ i, f i • tangentBasis dv i

private theorem fst_basis (v : Fin t → DualNumber (Polynomials r)) (i : Fin (1 + (r + t))) :
    (valueBasis (fun k => liftValue (X k) 0) v i).fst = basis (fun j => (v j).fst) i := by
  refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun j => ?_) (fun j => ?_)) i
  · simp [valueBasis, basis]
  · rw [valueBasis, basis, Fin.addCases_right, Fin.addCases_right, Fin.addCases_left, Fin.addCases_left]
    rfl
  · rw [valueBasis, basis, Fin.addCases_right, Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]

private theorem snd_basis (v : Fin t → DualNumber (Polynomials r)) (i : Fin (1 + (r + t))) :
    (valueBasis (fun k => liftValue (X k) 0) v i).snd = tangentBasis (fun j => (v j).snd) i := by
  refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun j => ?_) (fun j => ?_)) i
  · simp [valueBasis, tangentBasis]
  · rw [valueBasis, tangentBasis, Fin.addCases_right, Fin.addCases_right, Fin.addCases_left, Fin.addCases_left]
    rfl
  · rw [valueBasis, tangentBasis, Fin.addCases_right, Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]

@[simp] theorem fst_dual_form (f df : AffineForm r t) (v : Fin t → DualNumber (Polynomials r)) :
    (evaluateForm (fun i => liftValue (X i) 0) (fun i => liftScalar (f i) (df i)) v).fst =
      f.eval (fun j => (v j).fst) := by
  rw [evaluateForm, fst_sum, AffineForm.eval]
  apply Finset.sum_congr rfl
  intro i _
  rw [MvPolynomial.smul_eq_C_mul]
  change C (f i) * (valueBasis (fun k => liftValue (X k) 0) v i).fst = _
  rw [fst_basis]

@[simp] theorem snd_dual_form (f df : AffineForm r t) (v : Fin t → DualNumber (Polynomials r)) :
    (evaluateForm (fun i => liftValue (X i) 0) (fun i => liftScalar (f i) (df i)) v).snd =
      formVariation f df (fun j => (v j).fst) (fun j => (v j).snd) := by
  rw [evaluateForm, snd_sum, formVariation, AffineForm.eval, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [DualNumber.snd_mul]
  change C (f i) * (valueBasis (fun k => liftValue (X k) 0) v i).snd +
    C (df i) * (valueBasis (fun k => liftValue (X k) 0) v i).fst = _
  rw [fst_basis, snd_basis, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, add_comm]

theorem dualRegisters_push (p : Program r t) (l h : AffineForm r t) (d : StageForms r (t + 1) ℂ) :
    dualRegisters (p.push l h) d =
      let v := dualRegisters p d.prefix
      Fin.cons (α := fun _ : Fin (t + 1) => DualNumber (Polynomials r))
      (evaluateForm (fun i => liftValue (X i) 0)
          (fun i => liftScalar (l i) ((d (Fin.last t)).1 i)) v *
        evaluateForm (fun i => liftValue (X i) 0)
          (fun i => liftScalar (h i) ((d (Fin.last t)).2 i)) v) v := by
  have he : (dualForms (p.push l h) d).prefix = dualForms p d.prefix := by
    funext j
    simp only [StageForms.prefix, dualForms, operands, Fin.lastCases_castSucc]
    rfl
  have hl : dualForms (p.push l h) d (Fin.last t) =
      (fun i => liftScalar (l i) ((d (Fin.last t)).1 i),
       fun i => liftScalar (h i) ((d (Fin.last t)).2 i)) := by
    simp only [dualForms, operands, Fin.lastCases_last]
    rfl
  rw [dualRegisters, evaluateStages, he, hl]
  rfl

theorem dualRegisters_fst (p : Program r t) (d : StageForms r t ℂ) :
    (fun j => (dualRegisters p d j).fst) = p.registers := by
  induction p with
  | empty => funext j; exact j.elim0
  | push p l h ih =>
    rw [dualRegisters_push]
    funext j
    refine Fin.cases ?_ (fun i => congrFun (ih _) i) j
    simp only [Fin.cons_zero, Program.registers]
    change (evaluateForm _ (fun i => liftScalar (l i) _) _).fst *
      (evaluateForm _ (fun i => liftScalar (h i) _) _).fst = _
    rw [fst_dual_form, fst_dual_form, ih]

theorem dualOutput_fst (p : TupleProgram r t ι) (d : Direction r t ι) (i : ι) :
    (dualOutput p d i).fst = p.output i := by
  rw [dualOutput, fst_dual_form, dualRegisters_fst]
  rfl

noncomputable def basisTangentMap (i : Fin (1 + (r + t))) :
    (Fin t → Polynomials r) →ₗ[ℂ] Polynomials r :=
  Fin.addCases (fun _ => 0) (Fin.addCases (fun _ => 0) LinearMap.proj) i

private theorem basisTangentMap_apply (i : Fin (1 + (r + t))) (v : Fin t → Polynomials r) :
    basisTangentMap i v = tangentBasis v i := by
  refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (fun _ => ?_)) i
  · rw [basisTangentMap, tangentBasis, Fin.addCases_left, Fin.addCases_left, LinearMap.zero_apply]
  · rw [basisTangentMap, tangentBasis, Fin.addCases_right, Fin.addCases_right,
      Fin.addCases_left, Fin.addCases_left, LinearMap.zero_apply]
  · rw [basisTangentMap, tangentBasis, Fin.addCases_right, Fin.addCases_right,
      Fin.addCases_right, Fin.addCases_right, LinearMap.proj_apply]

noncomputable def formVariationMap (f : AffineForm r t) (v : Fin t → Polynomials r) :
    AffineForm r t × (Fin t → Polynomials r) →ₗ[ℂ] Polynomials r :=
  (∑ i, (LinearMap.proj i).smulRight (basis v i)).coprod (∑ i, f i • basisTangentMap i)

@[simp] theorem formVariationMap_apply (f df : AffineForm r t) (v dv : Fin t → Polynomials r) :
    formVariationMap f v (df, dv) = formVariation f df v dv := by
  simp only [formVariationMap, LinearMap.coprod_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, LinearMap.smul_apply, basisTangentMap_apply, formVariation, AffineForm.eval]

noncomputable def rightMul (g : Polynomials r) :
    Polynomials r →ₗ[ℂ] Polynomials r where
  toFun f := f * g
  map_add' := fun f h => add_mul f h g
  map_smul' := fun c f => smul_mul_assoc c f g

def prefixMap : StageForms r (t + 1) ℂ →ₗ[ℂ] StageForms r t ℂ :=
  LinearMap.pi (fun j => LinearMap.proj j.castSucc)

/-- Project to the left or right coefficient changes at the last product. -/
def operandMap (right : Bool) :
    StageForms r (t + 1) ℂ →ₗ[ℂ] AffineForm r t :=
  match right with
  | false => (LinearMap.fst ℂ _ _).comp (LinearMap.proj (Fin.last t))
  | true => (LinearMap.snd ℂ _ _).comp (LinearMap.proj (Fin.last t))

/-- Forward differentiation at a marked actual product program. -/
noncomputable def registerDerivative : (p : Program r t) →
    StageForms r t ℂ →ₗ[ℂ] (Fin t → Polynomials r)
  | .empty => 0
  | .push p l h =>
    let prev := (registerDerivative p).comp prefixMap
    let dl := (formVariationMap l p.registers).comp ((operandMap false).prod prev)
    let dh := (formVariationMap h p.registers).comp ((operandMap true).prod prev)
    let head := (rightMul (h.eval p.registers)).comp dl +
      (rightMul (l.eval p.registers)).comp dh
    LinearMap.pi (Fin.cases head (fun j => (LinearMap.proj j).comp prev))

theorem registerDerivative_push (p : Program r t) (l h : AffineForm r t) (d : StageForms r (t + 1) ℂ) :
    registerDerivative (p.push l h) d =
      let dv := registerDerivative p d.prefix
      Fin.cons (formVariation l (d (Fin.last t)).1 p.registers dv * h.eval p.registers +
        formVariation h (d (Fin.last t)).2 p.registers dv * l.eval p.registers) dv := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [registerDerivative, LinearMap.pi_apply, Fin.cases_zero, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.prod_apply, Function.prod, rightMul, LinearMap.coe_mk, AddHom.coe_mk,
      operandMap, LinearMap.proj_apply, LinearMap.fst_apply, LinearMap.snd_apply, prefixMap,
      formVariationMap_apply, Fin.cons_zero]
    rfl
  · rfl

theorem registerDerivative_eq_dual (p : Program r t) (d : StageForms r t ℂ) :
    registerDerivative p d = fun i => (dualRegisters p d i).snd := by
  induction p with
  | empty => funext i; exact i.elim0
  | push p l h ih =>
    rw [registerDerivative_push, dualRegisters_push]
    funext j
    refine Fin.cases ?_ (fun i => congrFun (ih _) i) j
    simp only [Fin.cons_zero, DualNumber.snd_mul, fst_dual_form, snd_dual_form, dualRegisters_fst, ih]
    ring

/-- The two-term coefficient calculation uses the same variable readout
coefficients for every baseline, including outputs with zero value. -/
noncomputable def J (p : TupleProgram r t ι) :
    Direction r t ι →ₗ[ℂ] (ι → Polynomials r) :=
  LinearMap.pi (fun i =>
    (formVariationMap (p.readout i) p.program.registers).comp
      (((LinearMap.proj i).comp (LinearMap.snd ℂ _ _)).prod
        ((registerDerivative p.program).comp (LinearMap.fst ℂ _ _))))

/-- Compute one output derivative from its readout and register changes. -/
@[simp] theorem J_apply (p : TupleProgram r t ι) (d : Direction r t ι) (i : ι) :
    J p d i = formVariation (p.readout i) (d.2 i) p.program.registers
      (registerDerivative p.program d.1) := by
  simp only [J, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.prod_apply, Function.prod,
    LinearMap.proj_apply, LinearMap.snd_apply, LinearMap.fst_apply, formVariationMap_apply]

theorem J_eq_dual (p : TupleProgram r t ι) (d : Direction r t ι) (i : ι) :
    J p d i = (dualOutput p d i).snd := by
  rw [J_apply, dualOutput, snd_dual_form, dualRegisters_fst, registerDerivative_eq_dual]

abbrev ObstructionSpace (p : TupleProgram r t ι) :=
  (ι → Polynomials r) ⧸ LinearMap.range (J p)

noncomputable def obstruction (p : TupleProgram r t ι) (v : ι → Polynomials r) :
    ObstructionSpace p :=
  (LinearMap.range (J p)).mkQ v

theorem obstruction_zero_iff (p : TupleProgram r t ι) (v : ι → Polynomials r) :
    obstruction p v = 0 ↔ ∃ d : Direction r t ι, ∀ i, (dualOutput p d i).snd = v i := by
  change Submodule.Quotient.mk v = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, fun i => (J_eq_dual p d i).symm.trans (congrFun hd i)⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, funext fun i => (J_eq_dual p d i).trans (hd i)⟩

/-- Choosing a lift identifies its entire fibre with the kernel by translation. -/
def liftFibreEquiv (p : TupleProgram r t ι) (d : Direction r t ι) :
    LinearMap.ker (J p) ≃ {e : Direction r t ι // J p e = J p d} where
  toFun k := ⟨d + k.val, by rw [map_add, LinearMap.mem_ker.mp k.property, add_zero]⟩
  invFun e := ⟨e.val - d, by rw [LinearMap.mem_ker, map_sub, e.property, sub_self]⟩
  left_inv k := Subtype.ext (add_sub_cancel_left d k.val)
  right_inv e := Subtype.ext (by change d + (e.val - d) = e.val; abel)

/-- Select or repeat actual readouts without rebuilding the shared product block. -/
def selectReadouts (p : TupleProgram r t ι) (f : κ → ι) : TupleProgram r t κ :=
  ⟨p.program, p.readout ∘ f⟩

def selectDirection (f : κ → ι) : Direction r t ι →ₗ[ℂ] Direction r t κ :=
  (LinearMap.fst ℂ _ _).prod
    (LinearMap.pi fun j => (LinearMap.proj (f j)).comp (LinearMap.snd ℂ _ _))

noncomputable def selectOutput (f : κ → ι) : (ι → Polynomials r) →ₗ[ℂ] (κ → Polynomials r) :=
  LinearMap.pi fun j => LinearMap.proj (f j)

theorem selectReadouts_output (p : TupleProgram r t ι) (f : κ → ι) :
    (selectReadouts p f).output = p.output ∘ f := rfl

/-- The coefficient and output selections commute with the actual differential. -/
theorem J_selectReadouts (p : TupleProgram r t ι) (f : κ → ι) :
    (J (selectReadouts p f)).comp (selectDirection f) =
      (selectOutput f).comp (J p) := by
  apply LinearMap.ext
  intro d
  funext j
  rfl

theorem selectDirection_ker (p : TupleProgram r t ι) (f : κ → ι)
    {d : Direction r t ι} (hd : d ∈ LinearMap.ker (J p)) :
    selectDirection f d ∈ LinearMap.ker (J (selectReadouts p f)) := by
  rw [LinearMap.mem_ker] at hd ⊢
  have h := DFunLike.congr_fun (J_selectReadouts p f) d
  change J (selectReadouts p f) (selectDirection f d) = selectOutput f (J p d) at h
  rw [h, hd, map_zero]

/-- The output selection descends to a map on residual classes. -/
noncomputable def selectObstruction (p : TupleProgram r t ι) (f : κ → ι) :
    ObstructionSpace p →ₗ[ℂ] ObstructionSpace (selectReadouts p f) :=
  (LinearMap.range (J p)).liftQ
    ((LinearMap.range (J (selectReadouts p f))).mkQ.comp (selectOutput f)) (by
      rintro _ ⟨d, rfl⟩
      apply LinearMap.mem_ker.mpr
      change Submodule.Quotient.mk (selectOutput f (J p d)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨selectDirection f d, DFunLike.congr_fun (J_selectReadouts p f) d⟩)

theorem selectObstruction_apply (p : TupleProgram r t ι) (f : κ → ι) (v : ι → Polynomials r) :
    selectObstruction p f (obstruction p v) = obstruction (selectReadouts p f) (selectOutput f v) :=
  rfl

end Incidence.ProductWitnessTangent
