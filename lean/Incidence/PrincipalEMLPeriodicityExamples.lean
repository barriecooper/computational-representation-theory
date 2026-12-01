module

public import Incidence.PrincipalEMLPeriodicity
public import Incidence.PrincipalEMLExamples

@[expose] public section

namespace Incidence.EMLCircuit.PeriodicityExamples

open Complex

theorem reflection_periodic_at_zero :
    Examples.reflection.eval Examples.oneScalar 0 =
      Examples.reflection.eval Examples.oneScalar (2 * (Real.pi : ℂ) * I) := by
  let U := {z : ℂ | exp z ∈ slitPlane}
  have hd : Examples.reflection.DefinedOn Examples.oneScalar U :=
    fun x hx => (Examples.reflection_defined_iff x).mpr hx
  have hzero : 0 ∈ U := by
    change exp 0 ∈ slitPlane
    simp
  have hperiod : exp (2 * (Real.pi : ℂ) * I) = exp 0 := by
    simpa only [zero_add] using exp_periodic 0
  have hp : 2 * (Real.pi : ℂ) * I ∈ U := by
    change exp (2 * (Real.pi : ℂ) * I) ∈ slitPlane
    rwa [hperiod]
  exact Examples.reflection.evalAt_eq_of_exp_eq hd hzero hzero hp hperiod.symm
    Examples.reflection.output_reachable (fun a ha => by
      change OperandNode.gate () 2 = .input a at ha
      cases ha)

/-- At exponent one, outputting the coordinate works on every disk even
with an unreachable gate whose two ports select that coordinate. -/
theorem coordinate_power_zero (r : ℝ) :
    Examples.disconnected.RepresentsConstantOne Examples.oneScalar
      (oneDisk r) (fun z => z ^ (2 ^ 0 : ℕ)) := by
  refine ⟨Examples.oneScalar_constantOne, fun z _ => ?_⟩
  simpa only [eval, pow_zero, pow_one] using
    Examples.disconnected.evalAt_input (s := Examples.oneScalar) (x := z)
      (show Examples.disconnected.dag.node Examples.disconnected.output = .input () from rfl)

theorem coordinate_not_periodic :
    Examples.disconnected.eval Examples.oneScalar 0 ≠
      Examples.disconnected.eval Examples.oneScalar (2 * (Real.pi : ℂ) * I) := by
  have h : Examples.disconnected.dag.node Examples.disconnected.output = .input () := rfl
  rw [eval, eval, Examples.disconnected.evalAt_input h, Examples.disconnected.evalAt_input h]
  intro he
  have him := congrArg Complex.im (Option.some.inj he)
  simp at him

theorem at_pi (n : ℕ) (hn : 0 < n) :
    ∃ (V : Type) (finite : Fintype V) (C : @EMLCircuit V Unit finite),
      C.RepresentsConstantOne scalarOne (oneDisk Real.pi) (fun z => z ^ (2 ^ n : ℕ)) :=
  (exists_constantOne_diskPower_iff Real.pi_pos hn).mpr le_rfl

end Incidence.EMLCircuit.PeriodicityExamples
