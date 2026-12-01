module

public import Incidence.PrincipalEMLScaleData
public import Incidence.PrincipalEMLExamples

@[expose] public section

namespace Incidence.EMLCircuit.Examples

open Complex

theorem restoration_one (k : Nat) :
    (integerRestoration 0 k).circuit.Represents scalarOne Set.univ (fun _ => 1) := by
  simpa using (integerRestoration 0 k).scale_value

theorem restoration_two_no_doubling :
    (integerRestoration 1 0).circuit.Represents scalarOne Set.univ (fun _ => 2) ∧
      (integerRestoration 1 0).circuit.dag.storedGateCount = 32 := by
  constructor
  · have h := (integerRestoration 1 0).scale_value
    norm_num at h ⊢
    exact h
  · exact integerRestoration_stored 1 0

theorem restoration_two_two_doublings :
    (integerRestoration 1 2).circuit.Represents scalarOne Set.univ (fun _ => 16) ∧
      (integerRestoration 1 2).circuit.dag.storedGateCount = 76 := by
  constructor
  · have h := (integerRestoration 1 2).scale_value
    norm_num at h ⊢
    exact h
  · exact integerRestoration_stored 1 2

theorem normalization_one :
    (integerNormalization 0).circuit.Represents scalarOne Set.univ (fun _ => 1) := by
  simpa using (integerNormalization 0).scale_value

theorem normalization_two :
    (integerNormalization 1).circuit.Represents scalarOne Set.univ (fun _ => (2 : ℂ)⁻¹) ∧
      (integerNormalization 1).circuit.dag.storedGateCount = 41 := by
  constructor
  · have h := (integerNormalization 1).scale_value
    norm_num at h ⊢
    exact h
  · exact integerNormalization_stored 1

def scaleExampleBase := (scalarBootstrapFragment (2 : Fin 4)).extend reflection

theorem reflection_one_value (x : ℂ) : reflection.evalAt scalarOne 2 x = some 1 :=
  reflection.evalAt_scalar (show reflection.dag.node 2 = .scalar () from rfl)

def scaleExampleInputs (U : Set ℂ) : ScaleInputs scaleExampleBase scalarOne U :=
  ⟨.inl 2, .inr 2, .inr 12, .inr 19,
    fun x _ => by simpa [scaleExampleBase] using reflection_one_value x,
    fun x _ => (scalarBootstrapFragment_values reflection 2 scalarOne x (reflection_one_value x)).1,
    fun x _ => (scalarBootstrapFragment_values reflection 2 scalarOne x (reflection_one_value x)).2.2.1,
    fun x _ => (scalarBootstrapFragment_values reflection 2 scalarOne x (reflection_one_value x)).2.2.2.2⟩

noncomputable def inputRestoration (U : Set ℂ) :=
  restoration (scaleExampleInputs U) (.inr 9) (B := 2) (by norm_num)
    (fun x _ => (scalarBootstrapFragment_values reflection 2 scalarOne x (reflection_one_value x)).2.1) 2

theorem restoration_preserves_existing_wires (U : Set ℂ) (v : Fin 4) (x : ℂ) :
    (inputRestoration U).circuit.evalAt scalarOne ((inputRestoration U).input (.inl v)) x =
      reflection.evalAt scalarOne v x :=
  ((inputRestoration U).inclusion.eval scalarOne x (.inl v)).trans
    ((scalarBootstrapFragment 2).evalAt_old reflection scalarOne x v)

theorem scaleExample_coordinate (U : Set ℂ) :
    scaleExampleBase.WireValue scalarOne U (.inl 3) id := by
  intro x _
  rw [scaleExampleBase, Fragment.evalAt_old]
  exact reflection.evalAt_input (show reflection.dag.node 3 = .input () from rfl)

theorem restoration_scales_coordinate :
    let U : Set ℂ := {x | 0 < x.re}
    let d := inputRestoration U
    (positiveScaling d.circuit (d.input (.inl 3)) d.leftLog d.rightLog d.constants.one).Represents
      scalarOne U (fun x => 16 * x) := by
  intro U d
  have h := d.scaleInput (scaleExample_coordinate U) (fun x hx => hx)
  norm_num [id] at h ⊢
  exact h

noncomputable def inputNormalization (U : Set ℂ) :=
  normalization (scaleExampleInputs U) (.inr 9) (B := 2) (by norm_num)
    (fun x _ => (scalarBootstrapFragment_values reflection 2 scalarOne x (reflection_one_value x)).2.1)

theorem normalization_scales_small_coordinate :
    let U : Set ℂ := {x | ‖x‖ < 1 / 2}
    let d := inputNormalization U
    (smallScaling d.circuit (d.input (.inl 3)) d.constants.zero d.constants.logTwo
      d.leftLog d.rightLog d.circuit.output d.constants.one).Represents
      scalarOne U (fun x => (2 : ℂ)⁻¹ * x) := by
  intro U d
  have h := d.scaleSmallInput (scaleExample_coordinate U) (fun x hx => hx)
  norm_num [id] at h ⊢
  exact h

end Incidence.EMLCircuit.Examples
