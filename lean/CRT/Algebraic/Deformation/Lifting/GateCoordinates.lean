module

public import CRT.Algebraic.Deformation.Lifting.CubicEstimate

/-!
Read an actual chronological gate in the output coordinates of an invertible raw readout.
Only the first four homogeneous components are needed. The row coefficients need no a priori
norm bound.
-/

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open scoped Matrix
noncomputable section

def combination {E : Type} [AddCommGroup E] [Module ℂ E] (w : Fin t → ℂ) (y : Fin t → E) :=
  ∑ j, w j • y j

def linearPart (f : Polynomials r) (i : Fin r) :=
  eval (Pi.single i 1) (homogeneousComponent 1 f)

/-- A padded operand, with a raw affine remainder of height at most M. -/
structure Operand (v : Fin t → Polynomials r) (M : ℝ) (f : Polynomials r)
    (w : Fin t → ℂ) : Prop where
  constant : ‖f.coeff 0 - combination w (fun i => (v i).coeff 0)‖ ≤ M
  linear : ∀ i, ‖linearPart f i - combination w (fun j => linearPart (v j) i)‖ ≤ M
  quadratic : homogeneousComponent 2 f = combination w (fun j => homogeneousComponent 2 (v j))
  cubic : homogeneousComponent 3 f = combination w (fun j => homogeneousComponent 3 (v j))

theorem operand_form (v : Fin t → Polynomials r) (f : AffineForm r t) {M : ℝ}
    (h : ∀ s, ‖f s‖ ≤ M) :
    Operand v M (f.eval v) (fun j => f (registerSlot j)) := by
  constructor
  · simpa [affine_constant,combination] using h (constantSlot r t)
  · intro i
    simpa [linearPart,affine_linear_at_unit,combination] using h (inputSlot t i)
  · simp [affine_quadratic,combination,smul_eq_C_mul]
  · simp [affine_cubic,combination,smul_eq_C_mul]

theorem Operand.extend {v : Fin t → Polynomials r} {M : ℝ} {f : Polynomials r}
    {w : Fin t → ℂ} (h : Operand v M f w) (g : Polynomials r) :
    Operand (Fin.cons g v) M f (Fin.cons 0 w) := by
  constructor
  · simpa [combination,Fin.sum_univ_succ] using h.constant
  · intro i
    simpa [combination,Fin.sum_univ_succ] using h.linear i
  · simpa [combination,Fin.sum_univ_succ] using h.quadratic
  · simpa [combination,Fin.sum_univ_succ] using h.cubic

/-- Actual evaluated operands and register slots, padded at every
subsequent push, in newest-first register order. -/
def gateData : {t : ℕ} → Program r t → Fin t →
    Polynomials r × Polynomials r × (Fin t → ℂ) × (Fin t → ℂ)
  | _, .empty => Fin.elim0
  | _, .push p l h => Fin.cons
      (l.eval p.registers,h.eval p.registers,Fin.cons 0 (fun i => l (registerSlot i)),
        Fin.cons 0 (fun i => h (registerSlot i)))
      (fun i =>
        let d := gateData p i
        (d.1,d.2.1,Fin.cons 0 d.2.2.1,Fin.cons 0 d.2.2.2))

theorem gate_operands (p : Program r t) {M : ℝ} (hs : SlotsBounded p M) (j : Fin t) :
    ∃ (f g : Polynomials r) (w z : Fin t → ℂ), gateData p j = (f,g,w,z) ∧
      p.registers j = f*g ∧
      w j = 0 ∧ z j = 0 ∧ Operand p.registers M f w ∧ Operand p.registers M g z := by
  induction p with
  | empty => exact j.elim0
  | @push t p l r ih =>
    have hp : SlotsBounded p M := fun i s => by
      simpa only [operands,Fin.lastCases_castSucc] using hs i.castSucc s
    have hl := operand_form p.registers l (M := M) (fun s => by
      simpa only [operands,Fin.lastCases_last] using (hs (Fin.last t) s).1)
    have hr := operand_form p.registers r (M := M) (fun s => by
      simpa only [operands,Fin.lastCases_last] using (hs (Fin.last t) s).2)
    let g := l.eval p.registers * r.eval p.registers
    refine Fin.cases ?_ (fun i => ?_) j
    · exact ⟨_,_,_,_,rfl,rfl,rfl,rfl,hl.extend g,hr.extend g⟩
    · obtain ⟨a,b,w,z,hd,he,hw,hz,ha,hb⟩ := ih hp i
      exact ⟨a,b,Fin.cons 0 w,Fin.cons 0 z,by simp [gateData,hd],by simpa [Program.registers] using he,
        by simpa using hw,by simpa using hz,ha.extend g,hb.extend g⟩

def raw (p : TupleProgram r t (Fin t)) : Matrix (Fin t) (Fin t) ℂ :=
  fun i j => p.readout i (registerSlot j)

theorem raw_operands (p : TupleProgram r t (Fin t)) {M : ℕ} (hs : slotHeight p ≤ M) (i : Fin t) :
    Operand p.program.registers M (p.output i) (raw p i) :=
  operand_form _ _ fun s => (slotHeight_le_iff _ _).mp hs (.inr (i,s))

theorem comb_change {E : Type} [AddCommGroup E] [Module ℂ E] (U : Matrix (Fin t) (Fin t) ℂ)
    (w : Fin t → ℂ) (y : Fin t → E) :
    combination w (fun i => combination (U i) y) = combination (w ᵥ* U) y := by
  simp only [combination,Finset.smul_sum,smul_smul,Matrix.vecMul,dotProduct,Finset.sum_smul]
  rw [Finset.sum_comm]

theorem comb_bound (w x : Fin t → ℂ) {B : ℝ} (h : ∀ j, ‖x j‖ ≤ B) :
    ‖combination w x‖ ≤ (t : ℝ)*‖w‖*B := by
  calc
    _ ≤ ∑ j, ‖w j • x j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin t, ‖w‖*B := Finset.sum_le_sum fun j _ => by
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm _ _) (h j) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

def part (p : TupleProgram r t (Fin t)) (d : ℕ) (w : Fin t → ℂ) :=
  combination w (fun i => homogeneousComponent d (p.output i))

theorem part_change (p : TupleProgram r t (Fin t)) {M : ℕ} (hs : slotHeight p ≤ M)
    (d : ℕ) (hd : d = 2 ∨ d = 3) (w : Fin t → ℂ) :
    part p d w = combination (w ᵥ* raw p) (fun i => homogeneousComponent d (p.program.registers i)) := by
  rw [← comb_change]
  rcases hd with rfl|rfl
  · exact congrArg (combination w) (funext fun i => (raw_operands p hs i).quadratic)
  · exact congrArg (combination w) (funext fun i => (raw_operands p hs i).cubic)

theorem raw_row (U : Matrix (Fin t) (Fin t) ℂ) (hu : IsUnit U.det) (j : Fin t) :
    U⁻¹ j ᵥ* U = Pi.single j 1 := by
  change (U⁻¹ * U) j = _
  rw [Matrix.nonsing_inv_mul _ hu]
  ext i
  simp [Matrix.one_apply,Pi.single_apply,eq_comm]

def corrected (b u v : Fin t → ℂ) (c d : ℂ) := b - c • v - d • u

theorem gate_equations (p : TupleProgram r t (Fin t)) {M : ℕ} (hs : slotHeight p ≤ M)
    (hu : IsUnit (raw p).det) (j : Fin t) :
    ∃ (f g : Polynomials r) (u v : Fin t → ℂ),
      gateData p.program j = (f,g,u ᵥ* raw p,v ᵥ* raw p) ∧
      p.program.registers j = f*g ∧
      Operand p.program.registers M f (u ᵥ* raw p) ∧
      Operand p.program.registers M g (v ᵥ* raw p) ∧
      let a := corrected ((raw p)⁻¹ j) u v (f.coeff 0) (g.coeff 0)
      a ≠ 0 ∧ part p 2 a = homogeneousComponent 1 f * homogeneousComponent 1 g ∧
      part p 3 a = homogeneousComponent 1 f * part p 2 v + homogeneousComponent 1 g * part p 2 u := by
  have hh := (slotHeight_le_iff _ _).mp hs
  obtain ⟨f,g,w,z,hdata,hfg,hw,hz,hf,hg⟩ := gate_operands p.program (M := M)
    (fun i s => ⟨hh (.inl ⟨i,false,s⟩),hh (.inl ⟨i,true,s⟩)⟩) j
  let u := w ᵥ* (raw p)⁻¹
  let v := z ᵥ* (raw p)⁻¹
  have H (w : Fin t → ℂ) : (w ᵥ* (raw p)⁻¹) ᵥ* raw p = w := by
    rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ hu,Matrix.vecMul_one]
  refine ⟨f,g,u,v,by rw [hdata]; simp only [u,v,H],hfg,by rwa [show u ᵥ* raw p = w from H w],by rwa [show v ᵥ* raw p = z from H z],?_⟩
  let a := corrected ((raw p)⁻¹ j) u v (f.coeff 0) (g.coeff 0)
  have ha : a ᵥ* raw p = Pi.single j 1 - f.coeff 0 • z - g.coeff 0 • w := by
    unfold a corrected
    rw [Matrix.sub_vecMul,Matrix.sub_vecMul,Matrix.smul_vecMul,Matrix.smul_vecMul,raw_row _ hu,
      show u ᵥ* raw p = w from H w,show v ᵥ* raw p = z from H z]
  have hp (d : ℕ) (hd : d = 2 ∨ d = 3) :
      part p d a = homogeneousComponent d (f*g) -
      f.coeff 0 • combination z (fun i => homogeneousComponent d (p.program.registers i)) -
      g.coeff 0 • combination w (fun i => homogeneousComponent d (p.program.registers i)) := by
    rw [part_change p hs d hd,ha]
    simp only [combination,Pi.sub_apply,Pi.smul_apply,sub_smul,smul_eq_mul,mul_smul,
      Finset.sum_sub_distrib,Finset.smul_sum]
    simp [Pi.single_apply,ite_smul,hfg]
  refine ⟨?_,?_,?_⟩
  · intro he
    have hh' := congrFun ha j
    rw [show a = 0 from he,Matrix.zero_vecMul] at hh'
    simp [hw,hz] at hh'
  · change part p 2 a = _
    rw [hp 2 (Or.inl rfl),← hf.quadratic,← hg.quadratic,homogeneousComponent_two_mul,
      homogeneousComponent_zero,homogeneousComponent_zero,smul_eq_C_mul,smul_eq_C_mul]
    ring
  · change part p 3 a = _
    rw [hp 3 (Or.inr rfl),← hf.cubic,← hg.cubic,homogeneous_three_mul,
      homogeneousComponent_zero,homogeneousComponent_zero,smul_eq_C_mul,smul_eq_C_mul,
      part_change p hs 2 (Or.inl rfl),part_change p hs 2 (Or.inl rfl),
      show u ᵥ* raw p = w from H w,show v ᵥ* raw p = z from H z,← hf.quadratic,← hg.quadratic]
    ring

theorem operand_bound (U : Matrix (Fin t) (Fin t) ℂ) (w x y : Fin t → ℂ)
    (a : ℂ) {M : ℝ} (hy : ∀ i, ‖y i‖ ≤ M)
    (hu : ∀ i, ‖y i - combination (U i) x‖ ≤ M)
    (ha : ‖a - combination (w ᵥ* U) x‖ ≤ M) :
    ‖a‖ ≤ M + t*‖w‖*(2*M) := by
  have hx (i) : ‖combination (U i) x‖ ≤ 2*M := by
    have hh := norm_sub_norm_le (combination (U i) x) (y i)
    rw [norm_sub_rev] at hh
    linarith [hu i,hy i]
  have h := comb_bound w _ hx
  rw [comb_change] at h
  linarith [norm_sub_norm_le a (combination (w ᵥ* U) x)]

end
end Incidence.ProductWitnessTangent
