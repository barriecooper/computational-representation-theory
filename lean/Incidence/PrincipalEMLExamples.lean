module

public import Incidence.PrincipalEML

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

end Incidence.EMLCircuit.Examples
