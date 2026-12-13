module

public import CRT.Algebraic.Deformation.Lifting.TruncatedHankel

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open scoped Matrix
noncomputable section

/-- Uniform bounds after t chronological pushes. A new operand adds one
raw slot factor to the previous register envelope. -/
def envelope (M : ℝ) : ℕ → ℝ
  | 0 => 1
  | t+1 => 2 * (((t:ℝ)+1)*M*envelope M t)^2

def operandSize (M : ℝ) (t : ℕ) := ((t:ℝ)+1)*M*envelope M t

theorem envelope_step (M : ℝ) (t : ℕ) :
    envelope M (t+1) = 2*(operandSize M t * operandSize M t) := by
  rw [envelope,operandSize,pow_two]

theorem envelope_le_operand {M : ℝ} (hm : 1 ≤ M) (t : ℕ) :
    1 ≤ envelope M t ∧ envelope M t ≤ operandSize M t := by
  induction t with
  | zero => simp [envelope,operandSize,hm]
  | succ t ih =>
    have h : 1 ≤ operandSize M t := ih.1.trans ih.2
    have hb : 1 ≤ envelope M (t+1) := by
      rw [envelope_step]
      nlinarith
    exact ⟨hb,le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le
      (by simp; positivity) hm)⟩

theorem envelope_power (M : ℝ) (t : ℕ) :
    envelope M t = envelope 1 t * M^(2^(t+1)-2) := by
  induction t with
  | zero => simp [envelope]
  | succ t ih =>
    have h : 2 ≤ 2^(t+1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := t); omega
    rw [envelope,ih,envelope,show 2^(t+1+1)-2 = 2 + (2^(t+1)-2)*2 by rw [pow_succ]; omega,
      pow_add M,pow_mul M]
    ring

theorem operand_power (M : ℝ) (t : ℕ) :
    operandSize M t = operandSize 1 t * M^(2^(t+1)-1) := by
  have h : 2 ≤ 2^(t+1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := t); omega
  unfold operandSize
  rw [envelope_power M,show 2^(t+1)-1 = (2^(t+1)-2)+1 by omega,pow_succ M]
  ring

/-- Registers are prepended, while operands are indexed in push order. -/
def scale (M : ℝ) : (t : ℕ) → Fin t → ℝ
  | 0 => Fin.elim0
  | t+1 => Fin.cons (envelope M (t+1)) (scale M t)

theorem scale_eq (M : ℝ) (t : ℕ) (j : Fin t) : scale M t j = envelope M (t-j.val) := by
  induction t with
  | zero => exact j.elim0
  | succ t ih => exact Fin.cases (by simp [scale]) (fun i => by simp [scale,ih]) j

theorem scale_pos {M : ℝ} (hm : 1 ≤ M) (j : Fin t) : 0 < scale M t j := by
  rw [scale_eq]
  exact lt_of_lt_of_le zero_lt_one (envelope_le_operand hm _).1

def formWeights (T : Matrix (Fin t) (Fin t) ℂ) (f : AffineForm r t) (j : Fin t) :=
  ∑ i, f (registerSlot i)*T i j

/-- Strictly upper triangular in the register order, which runs backwards
in time. Only the constant times quadratic cross terms propagate. -/
def feedback : {t : ℕ} → Program r t → Matrix (Fin t) (Fin t) ℂ
  | _, .empty => 0
  | _, .push p a b => Fin.cons
      (Fin.cons 0 (fun i => (p.output a).coeff 0*b (registerSlot i) +
        (p.output b).coeff 0*a (registerSlot i)))
      (fun i => Fin.cons 0 (feedback p i))

def transfer : {t : ℕ} → Program r t → Matrix (Fin t) (Fin t) ℂ
  | _, .empty => 0
  | _, .push p a b => Fin.cons
      (Fin.cons 1 (fun j => (p.output a).coeff 0*formWeights (transfer p) b j +
        (p.output b).coeff 0*formWeights (transfer p) a j))
      (fun i => Fin.cons 0 (transfer p i))

theorem feedback_triangular (p : Program r t) (i j : Fin t) (h : j ≤ i) :
    feedback p i j = 0 := by
  induction p with
  | empty => exact i.elim0
  | push p a b ih =>
    revert h
    refine Fin.cases ?_ (fun k => ?_) i
    · intro hj
      rw [Fin.le_zero_iff.mp hj]
      rfl
    · refine Fin.cases (fun _ => rfl) (fun l hl => ?_) j
      exact ih k l (Fin.succ_le_succ_iff.mp hl)

theorem transfer_equation (p : Program r t) :
    transfer p = 1 + feedback p * transfer p := by
  induction p with
  | empty => ext i; exact i.elim0
  | push p a b ih =>
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun k => ?_) i
    · refine Fin.cases ?_ (fun l => ?_) j
      · simp [feedback,transfer]
      · simp [feedback,transfer,eq_comm,
          formWeights,Finset.mul_sum,add_mul,Finset.sum_add_distrib,mul_assoc]
    · refine Fin.cases ?_ (fun l => ?_) j
      · simp [feedback,transfer]
      · have h := congrFun (congrFun ih k) l
        simpa [feedback,transfer,Matrix.mul_apply,Matrix.one_apply] using h

theorem transfer_inverse (p : Program r t) : transfer p = (1-feedback p)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [sub_mul,one_mul,sub_eq_iff_eq_add]
  exact transfer_equation p

def effectiveReadout (p : TupleProgram r t ι) : Matrix ι (Fin t) ℂ :=
  fun i => formWeights (transfer p.program) (p.readout i)

theorem effectiveReadout_eq (p : TupleProgram r t ι) :
    effectiveReadout p =
      (Matrix.of fun i j => p.readout i (registerSlot j)) * (1-feedback p.program)⁻¹ := by
  rw [← transfer_inverse]
  rfl

/-- The expansion stores the propagated coefficients with their own
generator scales. This avoids charging the largest gate twice. -/
def Controlled (M : ℝ) (G : Fin t → Polynomials r) (B : ℝ) (x : Polynomials r) (w : Fin t → ℂ) : Prop :=
  ‖x.coeff 0‖ ≤ B ∧
  (∀ i, ‖eval (Pi.single i 1) (homogeneousComponent 1 x)‖ ≤ B) ∧
  homogeneousComponent 2 x = ∑ j, w j • G j ∧
    ∀ j, ‖w j‖ * scale M t j ≤ B

private theorem sum_control {M B : ℝ} (hm : 0 ≤ M)
    (u v : Fin t → ℂ) (hu : ∀ i, ‖u i‖ ≤ M) (hv : ∀ i, ‖v i‖ ≤ B) :
    ‖∑ i, u i * v i‖ ≤ (t:ℝ)*M*B := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin t, M*B := Finset.sum_le_sum fun i _ => by
      rw [norm_mul]; exact mul_le_mul (hu i) (hv i) (norm_nonneg _) hm
    _ = _ := by simp [mul_assoc]

theorem controlled_form {M : ℝ} (hm : 1 ≤ M) (G : Fin t → Polynomials r)
    (v : Fin t → Polynomials r) {w : Matrix (Fin t) (Fin t) ℂ}
    (hv : ∀ i, Controlled M G (envelope M t) (v i) (w i))
    (f : AffineForm r t) (hf : ∀ s, ‖f s‖ ≤ M) :
    Controlled M G (operandSize M t) (f.eval v) (formWeights w f) := by
  let u := fun i => f (registerSlot i)
  have hu (i) : ‖u i‖ ≤ M := hf _
  have hB := (envelope_le_operand hm t).1
  have hs (z : ℂ) (a : Fin t → ℂ) (hz : ‖z‖ ≤ M) (ha : ∀ i, ‖a i‖ ≤ envelope M t) :
      ‖z + ∑ i, u i*a i‖ ≤ operandSize M t := by
    refine (norm_add_le _ _).trans ?_
    have he := sum_control (M := M) (by linarith) u a hu ha
    unfold operandSize
    nlinarith
  refine ⟨?_,fun i => ?_,?_⟩
  · rw [affine_constant]
    exact hs _ (fun i => (v i).coeff 0) (hf _) (fun i => (hv i).1)
  · rw [affine_linear_at_unit]
    exact hs _ (fun j => eval (Pi.single i 1) (homogeneousComponent 1 (v j)))
      (hf _) (fun j => (hv j).2.1 i)
  · have hw := fun i => (hv i).2.2.1
    have hb := fun i => (hv i).2.2.2
    unfold formWeights
    refine ⟨?_,fun j => ?_⟩
    · rw [affine_quadratic]
      simp only [hw,← smul_eq_C_mul,Finset.smul_sum,Finset.sum_smul,smul_smul]
      rw [Finset.sum_comm]
    · have hj := scale_pos hm j
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hj.le).trans ?_
      rw [Finset.sum_mul]
      calc
        _ ≤ ∑ _ : Fin t, M*envelope M t := Finset.sum_le_sum fun i _ => by
          rw [norm_mul,mul_assoc]
          exact mul_le_mul (hu i) (hb i j) (by positivity) (by linarith)
        _ ≤ _ := by simp [operandSize]; nlinarith

theorem Controlled.inherit {M : ℝ} (hm : 1 ≤ M) {G : Fin t → Polynomials r}
    {x : Polynomials r} {w : Fin t → ℂ} (h : Controlled M G (envelope M t) x w) (g : Polynomials r) :
    Controlled M (Fin.cons g G) (envelope M (t+1)) x (Fin.cons 0 w) := by
  obtain ⟨ha,hb,hw,hc⟩ := h
  obtain ⟨hl,hu⟩ := envelope_le_operand hm t
  have he : envelope M t ≤ envelope M (t+1) := by rw [envelope_step]; nlinarith
  refine ⟨ha.trans he,fun i => (hb i).trans he,?_,?_⟩
  · simp [Fin.sum_univ_succ,hw]
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp; linarith
    · simpa only [Fin.cons_succ,scale] using (hc i).trans he

theorem Controlled.push {M : ℝ} (hm : 1 ≤ M) {G : Fin t → Polynomials r}
    {x y : Polynomials r} {u v : Fin t → ℂ} (hx : Controlled M G (operandSize M t) x u)
    (hy : Controlled M G (operandSize M t) y v) :
    Controlled M (Fin.cons (homogeneousComponent 1 x * homogeneousComponent 1 y) G)
      (envelope M (t+1)) (x*y)
        (Fin.cons 1 (fun j => x.coeff 0*v j+y.coeff 0*u j)) := by
  obtain ⟨ax,bx,hu,bu⟩ := hx
  obtain ⟨ay,by',hv,bv⟩ := hy
  have ho := (norm_nonneg _).trans ax
  refine ⟨?_,fun i => ?_,?_,?_⟩
  · change ‖constantCoeff (x*y)‖ ≤ _
    rw [map_mul,norm_mul,envelope_step]
    exact (mul_le_mul ax ay (norm_nonneg _) ho).trans (by nlinarith)
  · rw [homogeneous_one_mul,envelope_step]
    simp only [homogeneousComponent_zero,map_add,map_mul,eval_C]
    exact norm_two_products ax (by' i) (bx i) ay
  · rw [homogeneousComponent_two_mul,homogeneousComponent_zero,homogeneousComponent_zero,
      hu,hv,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,one_smul,add_smul,Finset.sum_add_distrib,
      ← smul_smul,← Finset.smul_sum]
    simp only [smul_eq_C_mul]
    ring
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [scale]
    · simp only [Fin.cons_succ,scale]
      have hs := scale_pos hm i
      refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) hs.le).trans ?_
      rw [add_mul,norm_mul,norm_mul,mul_assoc,mul_assoc,envelope_step,two_mul]
      exact add_le_add (mul_le_mul ax (bv i) (by positivity) ho)
        (mul_le_mul ay (bu i) (by positivity) ho)

def SlotsBounded (p : Program r t) (M : ℝ) : Prop :=
  ∀ i : Fin t, ∀ s, ‖(operands p i).1 s‖ ≤ M ∧ ‖(operands p i).2 s‖ ≤ M

/-- Induction follows chronological pushes. The new generator occupies
register zero, with older generator weights shifted by one. -/
theorem register_control (p : Program r t) {M : ℝ} (hm : 1 ≤ M) (h : SlotsBounded p M) :
    (∀ i, Controlled M (quadraticGenerators p) (envelope M t) (p.registers i) (transfer p i)) ∧
    ∀ j u v, ‖quadraticPolarization (quadraticGenerators p j) u v‖ ≤ scale M t j := by
  induction p with
  | empty => exact ⟨fun i => i.elim0,fun i => i.elim0⟩
  | @push t p a b ih =>
    have hp : SlotsBounded p M := fun i s => by
      simpa only [operands,Fin.lastCases_castSucc] using h i.castSucc s
    have ha := controlled_form hm _ _ (ih hp).1 a (fun s => by
      simpa only [operands,Fin.lastCases_last] using (h (Fin.last t) s).1)
    have hb := controlled_form hm _ _ (ih hp).1 b (fun s => by
      simpa only [operands,Fin.lastCases_last] using (h (Fin.last t) s).2)
    constructor
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ha.push hm hb
      · exact ((ih hp).1 j).inherit hm _
    · intro j u v
      refine Fin.cases ?_ (fun i => ?_) j
      · let L := homogeneousComponent 1 (a.eval p.registers)
        let R := homogeneousComponent 1 (b.eval p.registers)
        have hL : L.IsHomogeneous 1 := homogeneousComponent_isHomogeneous _ _
        have hR : R.IsHomogeneous 1 := homogeneousComponent_isHomogeneous _ _
        change ‖quadraticPolarization (L*R) u v‖ ≤ envelope M (t+1)
        rw [quadraticPolarization,homogeneousComponent_eq_self (hL.mul hR),
          polarization_mul_linear hL hR,envelope_step]
        exact norm_two_products (ha.2.1 u) (hb.2.1 v) (hb.2.1 u) (ha.2.1 v)
      · exact (ih hp).2 i u v

theorem sequential_expansion [Fintype ι] (p : TupleProgram r t ι) (M : ℕ)
    (hm : 1 ≤ M) (hs : slotHeight p ≤ M) :
    (∀ j u v, ‖quadraticPolarization (quadraticGenerators p.program j) u v‖ ≤ scale M t j) ∧
    ∀ i, homogeneousComponent 2 (p.output i) =
      ∑ j, effectiveReadout p i j • quadraticGenerators p.program j ∧
      ∀ j, ‖effectiveReadout p i j‖ * scale M t j ≤ operandSize M t := by
  have hm' : 1 ≤ (M : ℝ) := by exact_mod_cast hm
  have h := (slotHeight_le_iff p M).mp hs
  obtain ⟨hr,hg⟩ := register_control p.program hm' (fun i s =>
    ⟨h (.inl ⟨i,false,s⟩),h (.inl ⟨i,true,s⟩)⟩)
  exact ⟨hg,fun i => (controlled_form hm' _ _ hr (p.readout i) (fun s => h (.inr (i,s)))).2.2⟩

/-- The unrolled register equations imply Q = G + B Q for the actual
homogeneous register parts, including constant contributions. -/
theorem register_recurrence (p : Program r t) {M : ℝ} (hm : 1 ≤ M) (hs : SlotsBounded p M)
    (i : Fin t) :
    homogeneousComponent 2 (p.registers i) = quadraticGenerators p i +
      ∑ k, feedback p i k • homogeneousComponent 2 (p.registers k) := by
  have h := fun j => ((register_control p hm hs).1 j).2.2.1
  have he (j) : transfer p i j = (1 : Matrix (Fin t) (Fin t) ℂ) i j +
      ∑ k, feedback p i k * transfer p k j :=
    congrFun (congrFun (transfer_equation p) i) j
  simp only [h,Finset.smul_sum,smul_smul]
  conv => lhs; arg 2; ext j; rw [he]
  simp only [add_smul,Finset.sum_add_distrib,Finset.sum_smul]
  rw [Finset.sum_comm (f := fun j k => (feedback p i k * transfer p k j) • quadraticGenerators p j)]
  simp [Matrix.one_apply,ite_smul]

theorem feedback_bound (p : Program r t) {M : ℝ} (hm : 1 ≤ M) (hs : SlotsBounded p M)
    (i j : Fin t) :
    ‖feedback p i j‖ ≤ 2*operandSize 1 (t-i.val-1)*M^(2^(t-i.val)) := by
  induction p with
  | empty => exact i.elim0
  | @push t p a b ih =>
    have hp : SlotsBounded p M := fun i s => by
      simpa only [operands,Fin.lastCases_castSucc] using hs i.castSucc s
    have ha (s) : ‖a s‖ ≤ M := by
      simpa only [operands,Fin.lastCases_last] using (hs (Fin.last t) s).1
    have hb (s) : ‖b s‖ ≤ M := by
      simpa only [operands,Fin.lastCases_last] using (hs (Fin.last t) s).2
    have pos (k : ℕ) : 0 < operandSize 1 k := zero_lt_one.trans_le
      ((envelope_le_operand (M := 1) le_rfl k).1.trans (envelope_le_operand le_rfl k).2)
    have mpos : 0 < M := by linarith
    refine Fin.cases ?_ (fun k => ?_) i
    · refine Fin.cases ?_ (fun l => ?_) j
      · simp only [feedback,Fin.cons_zero,norm_zero]; exact mul_nonneg (mul_nonneg (by norm_num) (pos _).le) (by positivity)
      · have hr := (register_control p hm hp).1
        have he := norm_two_products (controlled_form hm _ _ hr a ha).1 (hb (registerSlot l))
          (controlled_form hm _ _ hr b hb).1 (ha (registerSlot l))
        refine he.trans_eq ?_
        simp only [Fin.val_zero,Nat.sub_zero,Nat.add_sub_cancel,operand_power M]
        rw [mul_assoc (operandSize 1 t),← pow_succ, Nat.sub_add_cancel (Nat.one_le_two_pow (n := t+1))]
        ring
    · refine Fin.cases ?_ (fun l => ?_) j
      · simp only [feedback,Fin.cons_succ,Fin.cons_zero,norm_zero]; exact mul_nonneg (mul_nonneg (by norm_num) (pos _).le) (by positivity)
      · simpa only [feedback,Fin.cons_succ,Fin.val_succ,Nat.add_sub_add_right] using ih hp k l

/-- Column exponent in reverse register order. -/
theorem effectiveReadout_bound [Fintype ι] (p : TupleProgram r t ι) (M : ℕ)
    (hm : 1 ≤ M) (hs : slotHeight p ≤ M) (i : ι) (j : Fin t) :
    ‖effectiveReadout p i j‖ ≤ operandSize 1 t *
      (M:ℝ)^(1+2^(t+1)-2^(t-j.val+1)) := by
  have he := ((sequential_expansion p M hm hs).2 i).2 j
  have hm' : 1 ≤ (M:ℝ) := by exact_mod_cast hm
  let k := t-j.val
  have hk : 2 ≤ 2^(k+1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega
  have ht : 2^(k+1) ≤ 2^(t+1) := Nat.pow_le_pow_right (by decide) (by unfold k; omega)
  rw [scale_eq,envelope_power,operand_power] at he
  have hp : 0 < (M:ℝ) := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < (M:ℝ)^(2^(k+1)-2) by positivity)
  rw [mul_assoc (operandSize 1 t),← pow_add,
    show 1+2^(t+1)-2^(t-j.val+1)+(2^(k+1)-2) = 2^(t+1)-1 by change 1+2^(t+1)-2^(k+1)+_ = _; omega]
  exact le_trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (by positivity) (envelope_le_operand le_rfl k).1) (norm_nonneg _)) he

end
end Incidence.ProductWitnessTangent
