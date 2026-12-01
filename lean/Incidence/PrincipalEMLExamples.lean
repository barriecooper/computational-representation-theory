module

public import Incidence.PrincipalEMLArithmetic

@[expose] public section

namespace Incidence.EMLCircuit.Examples

open Complex

def reflectionNode (v : Fin 4) : OperandNode Unit Unit Unit :=
  if v.val < 2 then .gate () 2 else if v.val = 2 then .scalar () else .input ()

def reflectionOperand (v : Fin 4) (i : Fin (reflectionNode v).arity) : Fin 4 :=
  if v.val = 0 then (if i.val = 0 then 2 else 1)
  else if i.val = 0 then 3 else 2

/-- Index 0 is the output, 1 the inner EML gate, 2 the scalar, and 3 the input. -/
def reflection : EMLCircuit (Fin 4) Unit where
  dag :=
    { rankBound := 4
      rank := fun v => ⟨3 - v.val, by omega⟩
      node := reflectionNode
      operand := reflectionOperand
      operand_lt := by
        intro v i
        revert i
        revert v
        decide
      outputCount := 1
      output := fun _ => 0 }
  binary := by
    intro v n h
    change reflectionNode v = .gate () n at h
    unfold reflectionNode at h
    split at h
    · cases h
      rfl
    · split at h <;> contradiction
  singleOutput := rfl

def oneScalar : Unit → ℂ := fun _ => 1

theorem oneScalar_constantOne : ConstantOne oneScalar := fun _ => rfl

private def reflectionGates : Fin 2 ≃ reflection.dag.Gate where
  toFun j := ⟨⟨j.val, by omega⟩, by
    change (reflectionNode ⟨j.val, _⟩).isGate = true
    simp [reflectionNode, j.isLt, OperandNode.isGate]⟩
  invFun g := ⟨g.val.val, by
    have hg := g.property
    change (reflectionNode g.val).isGate = true at hg
    by_contra h
    simp only [reflectionNode, ite_eq_right h] at hg
    split at hg <;> contradiction⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem reflection_stored : reflection.dag.storedGateCount = 2 := by
  rw [OperandDAG.storedGateCount, Nat.card_congr reflectionGates.symm, Nat.card_fin]

private theorem reflection_gate_reachable (g : reflection.dag.Gate) :
    reflection.dag.Reachable g.val := by
  obtain ⟨j, rfl⟩ := reflectionGates.surjective g
  have hj : j = 0 ∨ j = 1 := by revert j; decide
  rcases hj with rfl | rfl
  · exact reflection.output_reachable
  · exact reflection.operand_reachable reflection.output_reachable
      (show reflection.dag.Port 0 from ⟨1, by decide⟩)

theorem reflection_reachable :
    Nat.card {g : reflection.dag.Gate // reflection.dag.Reachable g.val} = 2 := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv reflection_gate_reachable)]
  exact reflection_stored

private theorem reflection_eval (x : ℂ) :
    reflection.eval oneScalar x = gate (some 1) (some (exp x)) := by
  change reflection.evalAt oneScalar 0 x = _
  rw [reflection.evalAt_gate (show reflection.dag.node 0 = .gate () 2 from rfl)]
  change gate (reflection.evalAt oneScalar 2 x) (reflection.evalAt oneScalar 1 x) = _
  rw [reflection.evalAt_scalar (show reflection.dag.node 2 = .scalar () from rfl),
    reflection.evalAt_gate (show reflection.dag.node 1 = .gate () 2 from rfl)]
  change gate (some 1) (gate (reflection.evalAt oneScalar 3 x)
    (reflection.evalAt oneScalar 2 x)) = _
  rw [reflection.evalAt_input (show reflection.dag.node 3 = .input () from rfl),
    reflection.evalAt_scalar (show reflection.dag.node 2 = .scalar () from rfl)]
  simp [gate, oneScalar]

theorem reflection_defined_iff (x : ℂ) :
    reflection.safe oneScalar reflection.output x ↔ exp x ∈ slitPlane := by
  have h := reflection_eval x
  unfold eval evalAt at h
  by_cases hx : exp x ∈ slitPlane <;> by_cases hs : reflection.safe oneScalar reflection.output x <;>
    simp_all [gate]

theorem reflection_strip {x : ℂ} (hx : |x.im| < Real.pi) :
    reflection.eval oneScalar x = some (exp 1 - x) := by
  have hi := abs_lt.mp hx
  have hs : exp x ∈ slitPlane := expOpenPartialHomeomorph.map_source
    (show x ∈ expOpenPartialHomeomorph.source from hi)
  rw [reflection_eval]
  simp [gate, hs, log_exp hi.1 hi.2.le]

theorem reflection_represents_strip :
    reflection.RepresentsConstantOne oneScalar {x | |x.im| < Real.pi} (fun x => exp 1 - x) :=
  ⟨oneScalar_constantOne, fun _ hx => reflection_strip hx⟩

theorem reflection_zero : reflection.eval oneScalar 0 = some (exp 1) := by
  simpa using reflection_strip (x := 0) (by simpa using Real.pi_pos)

theorem gate_rejects_zero (u : ℂ) : gate (some u) (some 0) = none := by
  simp [gate, zero_notMem_slitPlane]

theorem gate_rejects_negative (u : ℂ) {r : ℝ} (hr : r < 0) :
    gate (some u) (some (r : ℂ)) = none := by
  simp [gate, ofReal_mem_slitPlane, hr.not_gt]

theorem reflection_pi : reflection.eval oneScalar ((Real.pi : ℂ) * I) = none := by
  rw [reflection_eval, exp_pi_mul_I]
  simpa using gate_rejects_negative 1 (r := -1) (neg_lt_zero.mpr zero_lt_one)

theorem reflection_pi_total_log :
    log (exp ((Real.pi : ℂ) * I)) = (Real.pi : ℂ) * I := by
  have hi : (((Real.pi : ℂ) * I)).im = Real.pi := by simp [mul_im]
  apply log_exp
  · rw [hi]
    exact (neg_lt_zero.mpr Real.pi_pos).trans Real.pi_pos
  · rw [hi]

theorem reflection_neg_pi : reflection.eval oneScalar (-((Real.pi : ℂ) * I)) = none := by
  rw [reflection_eval, exp_neg, exp_pi_mul_I, inv_neg_one]
  simpa using gate_rejects_negative 1 (r := -1) (neg_lt_zero.mpr zero_lt_one)

theorem wrong_scalar : ¬ ConstantOne (fun _ : Unit => 0) :=
  fun h => zero_ne_one (h ())

/-- The output is the coordinate; vertex 1 is a disconnected E(x,x) gate. -/
def disconnected : EMLCircuit (Fin 2) Unit where
  dag :=
    { rankBound := 2
      rank := id
      node := fun v => if v = 0 then .input () else .gate () 2
      operand := fun _ _ => 0
      operand_lt := by decide
      outputCount := 1
      output := fun _ => 0 }
  binary := by
    intro v n h
    change (if v = 0 then .input () else .gate () 2 : OperandNode Unit Unit Unit) = .gate () n at h
    split at h
    · contradiction
    · cases h
      rfl
  singleOutput := rfl

theorem disconnected_gate_unreachable : ¬ disconnected.dag.Reachable 1 := by
  have onlyInput (v : Fin 2) (p : disconnected.dag.Path v) : v = 0 := by
    cases p with
    | root j => exact j.property.symm
    | step _ i => exact i.property.symm
  rintro ⟨p⟩
  exact (by decide : (1 : Fin 2) ≠ 0) (onlyInput 1 p)

theorem disconnected_invalid_at_zero :
    disconnected.evalAt oneScalar 1 0 = none ∧ disconnected.eval oneScalar 0 = some 0 := by
  have hi := disconnected.evalAt_input (s := oneScalar) (x := 0)
    (show disconnected.dag.node 0 = .input () from rfl)
  constructor
  · rw [disconnected.evalAt_gate (show disconnected.dag.node 1 = .gate () 2 from rfl)]
    change gate (disconnected.evalAt oneScalar 0 0) (disconnected.evalAt oneScalar 0 0) = none
    rw [hi, gate_rejects_zero]
  · exact hi

/-- A coordinate and three supplied scalars, with no pre-existing gates. -/
def fragmentInputs : EMLCircuit (Fin 4) (Fin 4) where
  dag :=
    { rankBound := 1
      rank := fun _ => 0
      node := fun v => if v = 0 then .input () else .scalar v
      operand := fun v i => Fin.elim0 ⟨i.val, by
        have hi := i.isLt
        split at hi <;> exact hi⟩
      operand_lt := by
        intro v i
        have hi := i.isLt
        split at hi <;> simp [OperandNode.arity] at hi
      outputCount := 1
      output := fun _ => 0 }
  binary := by
    intro v n h
    change (if v = 0 then .input () else .scalar v : OperandNode Unit (Fin 4) Unit) =
      .gate () n at h
    split at h <;> cases h
  singleOutput := rfl

noncomputable def fragmentScalars (v : Fin 4) : ℂ :=
  if v = 1 then 1 else if v = 2 then (↑(Real.exp 1 - 1) : ℂ) else 0

private theorem fragmentInput_eval (x : ℂ) :
    fragmentInputs.evalAt fragmentScalars 0 x = some x :=
  fragmentInputs.evalAt_input (v := 0) (show fragmentInputs.dag.node 0 = .input () from rfl)

private theorem fragmentScalar_eval (x : ℂ) (v : Fin 4) (hv : v ≠ 0) :
    fragmentInputs.evalAt fragmentScalars v x = some (fragmentScalars v) :=
  fragmentInputs.evalAt_scalar (v := v) (by
    change (if v = 0 then .input () else .scalar v : OperandNode Unit (Fin 4) Unit) = .scalar v
    simp [hv])

private theorem log_exp_one : log (exp (1 : ℂ)) = 1 := by
  exact log_exp (by simpa using Real.pi_pos) (by simpa using Real.pi_pos.le)

private theorem fragmentOne_eval (x : ℂ) :
    fragmentInputs.evalAt fragmentScalars 1 x = some 1 := by
  rw [fragmentScalar_eval x 1 (by decide)]
  rfl

theorem supplied_shift :
    ((shiftFragment 0 3 1 1).extend fragmentInputs).Represents fragmentScalars
      {x | |x.im| < Real.pi} (fun x => x + ((Real.exp 1 - 1 : ℝ) : ℂ)) := by
  refine shift_represents fragmentInputs fragmentScalars _ 0 3 1 1 id
    (a := 1) (b := Real.exp 1) zero_lt_one (Real.exp_pos _) ?_ ?_ ?_ ?_
  · exact fun x hx => ⟨fragmentInput_eval x, hx⟩
  · intro x _
    rw [fragmentScalar_eval x 3 (by decide)]
    simp [fragmentScalars]
  · intro x _
    simpa [ofReal_exp, log_exp_one] using fragmentOne_eval x
  · exact fun x _ => fragmentOne_eval x

theorem supplied_shift_rejects_boundaries :
    let C := (shiftFragment 0 3 1 1).extend fragmentInputs
    C.eval fragmentScalars ((Real.pi : ℂ) * I) = none ∧
      C.eval fragmentScalars (-((Real.pi : ℂ) * I)) = none := by
  dsimp only
  have hneg : (-1 : ℂ) ∉ slitPlane := by
    rw [← ofReal_one, ← ofReal_neg, ofReal_mem_slitPlane]
    norm_num
  constructor
  · rw [shift_eval_eq, fragmentInput_eval, fragmentOne_eval]
    simp [gate, exp_pi_mul_I, hneg]
  · rw [shift_eval_eq, fragmentInput_eval, fragmentOne_eval]
    simp [gate, exp_neg, exp_pi_mul_I, hneg]

theorem supplied_log_on_imaginary_axis :
    ((logFragment 0 1).extend fragmentInputs).eval fragmentScalars I = some (log I) := by
  apply log_represents fragmentInputs fragmentScalars {I} 0 1 id
  · intro x hx
    have he : x = I := hx
    subst x
    exact ⟨fragmentInput_eval I, mem_slitPlane_iff.mpr (Or.inr (by simp))⟩
  · exact fun x _ => fragmentOne_eval x
  · rfl

theorem supplied_log_rejects_zero :
    ((logFragment 0 1).extend fragmentInputs).eval fragmentScalars 0 = none := by
  rw [log_eval_eq, fragmentInput_eval, fragmentOne_eval, gate_rejects_zero]
  simp [gate]

theorem supplied_zero_minuend :
    (fragmentInputs.zeroSubtractionCircuit 2 0 1 3 1).Represents fragmentScalars
      {x | |x.im| < Real.pi} (fun x => -x) := by
  have hp : 0 < Real.exp 1 - 1 := by
    apply sub_pos.mpr
    calc
      1 = Real.exp 0 := Real.exp_zero.symm
      _ < Real.exp 1 := Real.exp_lt_exp.mpr zero_lt_one
  refine zeroSubtraction_represents fragmentInputs fragmentScalars _ 2 0 1 3 1 id hp
    ?_ ?_ ?_ ?_ ?_
  · intro x _
    rw [fragmentScalar_eval x 2 (by decide)]
    rfl
  · exact fun x hx => ⟨fragmentInput_eval x, hx⟩
  · intro x _
    rw [sub_add_cancel]
    simpa [ofReal_exp, log_exp_one] using fragmentOne_eval x
  · intro x _
    rw [fragmentScalar_eval x 3 (by decide)]
    rfl
  · exact fun x _ => fragmentOne_eval x

/-- Both operands select the coordinate wire. The added cost is still five gates. -/
theorem shared_subtraction :
    (fragmentInputs.subtractionCircuit 0 0 1).Represents fragmentScalars
      {x | 0 < x.re ∧ |x.im| < Real.pi} (fun _ => 0) ∧
    (fragmentInputs.subtractionCircuit 0 0 1).dag.storedGateCount =
      fragmentInputs.dag.storedGateCount + 5 := by
  refine ⟨?_, subtraction_stored _ _ _ _⟩
  simpa only [id_eq, sub_self] using subtraction_represents fragmentInputs fragmentScalars
    {x | 0 < x.re ∧ |x.im| < Real.pi} 0 0 1 id id
    (fun x hx => ⟨fragmentInput_eval x, hx.1⟩)
    (fun x hx => ⟨fragmentInput_eval x, hx.2⟩)
    (fun x _ => fragmentOne_eval x)

def arithmeticInputs : EMLCircuit (Fin 8) (Fin 8) where
  dag :=
    { rankBound := 1
      rank := fun _ => 0
      node := fun v => if v = 0 then .input () else .scalar v
      operand := fun v i => by
        split at i <;> exact Fin.elim0 i
      operand_lt := by
        intro v i
        split at i <;> exact Fin.elim0 i
      outputCount := 1
      output := fun _ => 0 }
  binary := by
    intro v n h
    change (if v = 0 then .input () else .scalar v : OperandNode Unit (Fin 8) Unit) =
      .gate () n at h
    split at h <;> cases h
  singleOutput := rfl

noncomputable def arithmeticValuation (v : Fin 8) : ℂ :=
  if v = 1 then 1 else if v = 2 then 2 else if v = 3 then log 3 else
  if v = 4 then log 2 else if v = 5 then log (((1 + Real.log 100 : ℝ) : ℂ)) else
  if v = 6 then 100 else 0

-- The zero scalar and coordinate have distinct vertices.
private theorem arithmetic_coord (U : Set ℂ) :
    arithmeticInputs.WireValue arithmeticValuation U 0 id :=
  fun x _ => arithmeticInputs.evalAt_input (v := 0) (by rfl)

private theorem arithmetic_scalar (U : Set ℂ) (v : Fin 8) (hv : v ≠ 0) :
    arithmeticInputs.WireValue arithmeticValuation U v (fun _ => arithmeticValuation v) :=
  fun _ _ => arithmeticInputs.evalAt_scalar (v := v) (by
    change (if v = 0 then .input () else .scalar v : OperandNode Unit (Fin 8) Unit) = .scalar v
    simp [hv])

/-- The same coordinate wire is used twice, including at zero and on both real signs. -/
theorem arithmetic_shared_controls :
    let U := {x : ℂ | ‖x‖ < 1 / 2}
    (arithmeticInputs.shiftedAddition 0 0 2 7 3 1).Represents arithmeticValuation U
      (fun x => x + x) ∧
    (arithmeticInputs.shiftedSubtraction 0 0 7 3 1).Represents arithmeticValuation U
      (fun _ => 0) := by
  dsimp only
  constructor
  · apply smallAddition_represents _ _ _ _ _ _ _ _ _ id id
    · exact arithmetic_coord _
    · exact arithmetic_coord _
    · exact arithmetic_scalar _ 2 (by decide)
    · exact arithmetic_scalar _ 7 (by decide)
    · exact arithmetic_scalar _ 3 (by decide)
    · exact arithmetic_scalar _ 1 (by decide)
    · exact fun _ hx => hx
    · exact fun _ hx => hx
  · simpa only [id_eq, sub_self] using smallSubtraction_represents arithmeticInputs
      arithmeticValuation {x : ℂ | ‖x‖ < 1 / 2} 0 0 7 3 1 id id
      (arithmetic_coord _) (arithmetic_coord _) (arithmetic_scalar _ 7 (by decide))
      (arithmetic_scalar _ 3 (by decide)) (arithmetic_scalar _ 1 (by decide))
      (fun _ hx => hx) (fun _ hx => hx)

/-- The result at a nonreal input can lie outside the principal strip. -/
theorem arithmetic_large_scaling_control :
    (arithmeticInputs.smallScaling 0 7 4 7 5 6 1).eval arithmeticValuation (I / 4) =
      some (100 * (I / 4)) ∧ Real.pi < |((100 : ℂ) * (I / 4)).im| := by
  have hnorm : ‖I / (4 : ℂ)‖ < 1 / 2 := by rw [norm_div, norm_I]; norm_num
  have hlog : 0 ≤ Real.log 100 := Real.log_nonneg (by norm_num)
  have h := smallScaling_represents arithmeticInputs arithmeticValuation
    {x : ℂ | ‖x‖ < 1 / 2} 0 7 4 7 5 6 1 id (c := 100) (p := 1)
    (q := 1 + Real.log 100) (by norm_num) zero_lt_one (by linarith) (by ring)
    (arithmetic_coord _) (fun _ hx => hx) (arithmetic_scalar _ 7 (by decide))
    (arithmetic_scalar _ 4 (by decide))
    (by rw [ofReal_one, log_one]; exact arithmetic_scalar _ 7 (by decide))
    (arithmetic_scalar _ 5 (by decide)) (arithmetic_scalar _ 6 (by decide))
    (arithmetic_scalar _ 1 (by decide)) (I / 4) hnorm
  constructor
  · simpa using h
  · have he : ((100 : ℂ) * (I / 4)).im = 25 := by
      rw [show (100 : ℂ) * (I / 4) = 25 * I by ring]
      simp [mul_im]
    rw [he, abs_of_nonneg (by norm_num)]
    linarith [Real.pi_div_two_le_two]


/-- Both operands share the coordinate. Check zero and a square with nonreal value. -/
theorem multiplication_square_controls :
    let C := arithmeticInputs.smallMultiplication 0 0 2 7 4 3 1
    C.eval arithmeticValuation 0 = some 0 ∧
      C.eval arithmeticValuation ((1 + I) / 4) = some (I / 8) ∧
      C.dag.storedGateCount = arithmeticInputs.dag.storedGateCount + 68 := by
  dsimp only
  have h := smallMultiplication_represents arithmeticInputs arithmeticValuation
    {x : ℂ | ‖x‖ < 1 / 2} 0 0 2 7 4 3 1 id id (arithmetic_coord _) (arithmetic_coord _)
    (arithmetic_scalar _ 2 (by decide)) (arithmetic_scalar _ 7 (by decide))
    (arithmetic_scalar _ 4 (by decide)) (arithmetic_scalar _ 3 (by decide))
    (arithmetic_scalar _ 1 (by decide)) (fun _ hx => hx) (fun _ hx => hx)
  refine ⟨?_, ?_, smallMultiplication_stored _ _ _ _ _ _ _ _⟩
  · have hzero : ‖(0 : ℂ)‖ < 1 / 2 := by norm_num
    simpa using h 0 hzero
  · have hsmall : ‖((1 + I) / 4 : ℂ)‖ < 1 / 2 := by
      rw [norm_div, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
      have hnorm : ‖(1 + I : ℂ)‖ ^ 2 = 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]
        simp
        norm_num
      nlinarith [norm_nonneg (1 + I : ℂ)]
    have he : ((1 + I) / 4 : ℂ) * ((1 + I) / 4) = I / 8 := by
      linear_combination (1 / 16 : ℂ) * I_mul_I
    simpa only [id_eq, he] using h ((1 + I) / 4) hsmall

/-- Use the spare scalar wire for a negative operand in the sign control. -/
noncomputable def multiplicationValuation (v : Fin 8) : ℂ :=
  if v = 6 then -1 / 4 else arithmeticValuation v

theorem multiplication_opposite_signs :
    (arithmeticInputs.smallMultiplication 0 6 2 7 4 3 1).eval multiplicationValuation
      (1 / 4) = some (-1 / 16) := by
  let U := {x : ℂ | ‖x‖ < 1 / 2}
  have coord : arithmeticInputs.WireValue multiplicationValuation U 0 id :=
    fun _ _ => arithmeticInputs.evalAt_input (v := 0) rfl
  have scalar (v : Fin 8) (hv : v ≠ 0) :
      arithmeticInputs.WireValue multiplicationValuation U v (fun _ => multiplicationValuation v) :=
    fun _ _ => arithmeticInputs.evalAt_scalar (v := v) (by
      change (if v = 0 then .input () else .scalar v : OperandNode Unit (Fin 8) Unit) = .scalar v
      simp [hv])
  have hpos : ‖(1 / 4 : ℂ)‖ < 1 / 2 := by rw [norm_div]; norm_num
  have hneg : ‖(-1 / 4 : ℂ)‖ < 1 / 2 := by rw [norm_div]; norm_num
  have h := smallMultiplication_represents arithmeticInputs multiplicationValuation
    U 0 6 2 7 4 3 1 id (fun _ => (-1 / 4 : ℂ))
    coord (scalar 6 (by decide)) (scalar 2 (by decide)) (scalar 7 (by decide))
    (scalar 4 (by decide)) (scalar 3 (by decide)) (scalar 1 (by decide))
    (fun _ hx => hx) (fun _ _ => hneg) (1 / 4) hpos
  norm_num at h ⊢
  exact h

end Incidence.EMLCircuit.Examples
