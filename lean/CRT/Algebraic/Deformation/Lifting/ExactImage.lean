module

public import CRT.Algebraic.Deformation.Lifting.CoefficientGeometry
public import CRT.Algebraic.Deformation.AffineTransport
public import CRT.Algebraic.Deformation.ReadoutMix

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms

noncomputable def ExactOutput (r t : Nat) (ι : Type) : Set (ι → Polynomials r) :=
  Set.range (TupleProgram.output (r := r) (t := t) (ι := ι))

/-- Add one unused product register. Since registers are newest first,
all pre-existing register coefficients shift by one. -/
def padReadout (f : AffineForm r t) : AffineForm r (t + 1) :=
  Fin.addCases (fun _ => f (constantSlot r t))
    (Fin.addCases (fun i => f (inputSlot t i)) (Fin.cons 0 (fun j => f (registerSlot j))))

def padProgram (p : TupleProgram r t ι) : TupleProgram r (t + 1) ι :=
  ⟨p.program.push 0 0, fun i => padReadout (p.readout i)⟩

theorem padProgram_output (p : TupleProgram r t ι) : (padProgram p).output = p.output := by
  funext i
  unfold padProgram TupleProgram.output Program.output
  simp only
  rw [← evaluateForm_baseline, ← evaluateForm_baseline, evaluateForm_slots, evaluateForm_slots]
  simp [padReadout, constantSlot, inputSlot, registerSlot, Fin.addCases_left,
    Fin.addCases_right, Program.registers, Fin.sum_univ_succ]

theorem exactOutput_step (r t : Nat) (ι : Type) :
    ExactOutput r t ι ⊆ ExactOutput r (t + 1) ι := by
  rintro _ ⟨p, rfl⟩
  exact ⟨padProgram p, padProgram_output p⟩

theorem exactOutput_mono (r : Nat) (ι : Type) : Monotone (fun t => ExactOutput r t ι) :=
  monotone_nat_of_le_succ fun t => exactOutput_step r t ι

theorem exactOutput_substitution (T : AffineCoordinates r s ℂ) {f : ι → Polynomials r}
    (hf : f ∈ ExactOutput r t ι) :
    (fun i => T.substitution (f i)) ∈ ExactOutput s t ι := by
  obtain ⟨p, rfl⟩ := hf
  exact ⟨T.pullTuple p, funext (T.output_pull p)⟩

theorem exactOutput_mix [Fintype ι] (A : Matrix κ ι ℂ) {f : ι → Polynomials r}
    (hf : f ∈ ExactOutput r t ι) :
    mix A f ∈ ExactOutput r t κ := by
  obtain ⟨p, rfl⟩ := hf
  exact ⟨mixReadouts p A, mixReadouts_output p A⟩

noncomputable def exactCoordinates (r t : Nat) (ι : Type) : Set (ι × DegreeBox r t → ℂ) :=
  Set.range (@coordinates r t ι)

noncomputable def euclideanBorder (r t : Nat) (ι : Type) : Set (ι × DegreeBox r t → ℂ) :=
  closure (exactCoordinates r t ι)

/-- The affine Zariski closure is described by all polynomial equations
vanishing on the exact image in the specified coefficient coordinates. -/
noncomputable def equationClosure (r t : Nat) (ι : Type) : Set (ι × DegreeBox r t → ℂ) :=
  {c | ∀ f : MvPolynomial (ι × DegreeBox r t) ℂ,
    (∀ d ∈ exactCoordinates r t ι, eval d f = 0) → eval c f = 0}

theorem exact_le_euclidean (r t : Nat) (ι : Type) :
    exactCoordinates r t ι ⊆ euclideanBorder r t ι := subset_closure

theorem euclidean_le_equationClosure (r t : Nat) (ι : Type) :
    euclideanBorder r t ι ⊆ equationClosure r t ι := by
  intro c hc f hzero
  have hcont : Continuous (fun d => eval d f) := by
    simp only [eval_eq]
    fun_prop
  have hsubset : exactCoordinates r t ι ⊆ {d | eval d f = 0} := fun d hd => hzero d hd
  exact closure_minimal hsubset (isClosed_eq hcont continuous_const) hc

end Incidence.ProductWitnessTangent
