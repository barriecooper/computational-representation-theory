module

public import CRT.Analytic.EML.ODE
public import CRT.Examples.Analytic.EML.Examples
import CRT.Analytic.EML.Results.DiskPower

@[expose] public section

namespace Incidence.EMLCircuit.Examples

open Complex

noncomputable def reflectionValue (v : Fin 4) (z : ℂ) : ℂ :=
  if v = 0 then exp 1 - z else if v = 1 then exp z else if v = 2 then 1 else z

/-- The right operand at the output has the entire lift z, including where
its exponential meets the principal cut. The scalar producer is shared. -/
noncomputable def reflectionCompatible : reflection.Compatible oneScalar Set.univ where
  value := reflectionValue
  lift v z := if v = 0 then z else 0
  analyticValue v _ z _ := by
    fin_cases v
    · change AnalyticAt ℂ ((fun _ : ℂ => exp 1) - id) z
      exact analyticAt_const.sub analyticAt_id
    · change AnalyticAt ℂ exp z
      exact (analyticAt_id : AnalyticAt ℂ id z).cexp'
    · change AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z
      exact analyticAt_const
    · change AnalyticAt ℂ id z
      exact analyticAt_id
  input v a _ h z _ := by
    fin_cases v
    all_goals first | contradiction | simp [reflectionValue]
  scalar v a _ h z _ := by
    fin_cases v
    all_goals first | contradiction | simp [reflectionValue, oneScalar]
  gate v n h _ := by
    have hn := reflection.binary v n h
    subst n
    fin_cases v
    · change AnalyticOnNhd ℂ (fun z : ℂ => z) Set.univ ∧
        Set.EqOn (fun z => exp z) (reflectionValue 1) Set.univ ∧
        Set.EqOn (reflectionValue 0) (fun z => exp (reflectionValue 2 z) - z) Set.univ
      exact ⟨fun _ _ => analyticAt_id, fun _ _ => by simp [reflectionValue],
        fun _ _ => by simp [reflectionValue]⟩
    · change AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) Set.univ ∧
        Set.EqOn (fun _ => exp 0) (reflectionValue 2) Set.univ ∧
        Set.EqOn (reflectionValue 1) (fun z => exp (reflectionValue 3 z) - 0) Set.univ
      exact ⟨fun _ _ => analyticAt_const, fun _ _ => by simp [reflectionValue],
        fun _ _ => by simp [reflectionValue]⟩
    · contradiction
    · contradiction

theorem reflection_polynomial_output (z : ℂ) :
    MvPolynomial.eval (reflection.odeTrajectory reflectionCompatible z)
      (reflection.odeOutput oneScalar) = exp 1 - z := by
  rw [reflection.eval_odeOutput reflectionCompatible (Set.mem_univ z)]
  rfl

theorem reflection_output_derivative_at_cut :
    HasDerivAt (reflectionCompatible.value reflection.output) (-1) ((Real.pi : ℂ) * I) := by
  change HasDerivAt ((fun _ : ℂ => exp 1) - (fun z => z)) (-1) _
  simpa only [zero_sub] using (hasDerivAt_const ((Real.pi : ℂ) * I) (exp 1)).sub
    (hasDerivAt_id' ((Real.pi : ℂ) * I))

theorem reflection_polynomial_field_at_cut :
    let g : reflection.ODEGate := ⟨reflection.output, reflection.output_reachable, 2, rfl⟩
    MvPolynomial.eval
      (reflection.odeTrajectory reflectionCompatible ((Real.pi : ℂ) * I))
      (reflection.odeField (some (g, 0))) = -1 := by
  dsimp only
  exact (reflection.hasDerivAt_trajectory reflectionCompatible isOpen_univ (Set.mem_univ _)
    (some (⟨reflection.output, reflection.output_reachable, 2, rfl⟩, 0))).unique
    reflection_output_derivative_at_cut

theorem disconnected_odeGate_empty : IsEmpty disconnected.ODEGate := by
  constructor
  rintro ⟨v, hv, n, hn⟩
  fin_cases v
  · contradiction
  · exact disconnected_gate_unreachable hv

theorem disconnected_ode_dimension : Fintype.card disconnected.ODEIndex = 1 := by
  let _ := disconnected_odeGate_empty
  rw [disconnected.card_odeIndex, Fintype.card_of_isEmpty]

theorem disconnected_ode_at_zero :
    disconnected.evalAt oneScalar 1 0 = none ∧
      MvPolynomial.eval (disconnected.odeTrajectory (disconnected.principalCompatible oneScalar) 0)
        (disconnected.odeOutput oneScalar) = 0 := by
  refine ⟨disconnected_invalid_at_zero.1, ?_⟩
  change MvPolynomial.eval _ (MvPolynomial.X none) = _
  rw [MvPolynomial.eval_X]
  rfl


/-- Make the repeated-port gate the output, so both derivative terms now use
the same reachable coordinate producer. -/
def repeatedPort : EMLCircuit (Fin 2) Unit :=
  { disconnected with dag := { disconnected.dag with output := fun _ => 1 } }

theorem repeatedPort_derivative_polynomial :
    repeatedPort.odeDerivative repeatedPort.output repeatedPort.output_reachable =
      let g : repeatedPort.ODEGate := ⟨repeatedPort.output, repeatedPort.output_reachable, 2, rfl⟩
      MvPolynomial.X (some (g, 1)) - MvPolynomial.X (some (g, 2)) := by
  rw [odeDerivative]
  split
  · contradiction
  · contradiction
  · rename_i n h
    have hn := repeatedPort.binary _ n h
    subst n
    have hone (hv : repeatedPort.dag.Reachable 0) : repeatedPort.odeDerivative 0 hv = 1 := by
      rw [odeDerivative]
      rfl
    have hoperand (i : Fin 2) :
        repeatedPort.odeDerivative (repeatedPort.dag.operand _ (repeatedPort.port _ h i))
          (repeatedPort.operand_reachable repeatedPort.output_reachable _) = 1 :=
      hone _
    dsimp only
    erw [hoperand 0]
    simp only [mul_one]

def scalarOutput : EMLCircuit (Fin 4) Unit :=
  { reflection with dag := { reflection.dag with output := fun _ => 2 } }

theorem scalar_output_polynomial :
    scalarOutput.odeOutput oneScalar = MvPolynomial.C 1 := by
  rw [odeOutput]
  rfl

example : (0 : ℂ) ∉ oneDisk 1 := by
  simp [oneDisk]

example (estimate : PolynomialMultiplicityEstimate.{0}) {n : ℕ} (hn : 0 < n)
    (C : EMLCircuit (Fin 4) Unit)
    (h : C.RepresentsConstantOne scalarOne (oneDisk Real.pi) (fun z => z ^ (2 ^ n : ℕ))) :
    let g := C.dag.storedGateCount
    2 ^ n ≤ 2 ^ (3 * g + 2) * (3 * g * (g + 1)) ^ (3 * g + 1) := by
  have hd : oneDisk Real.pi = Metric.ball (1 : ℂ) Real.pi := by
    ext z
    simp [oneDisk, Metric.mem_ball, Complex.dist_eq]
  exact Represents.disk_power_multiplicity_bound C estimate hn
    (by linarith [Real.two_le_pi]) (hd ▸ h.2)

end Incidence.EMLCircuit.Examples
