module

public import CRT.Algebraic.Observation.FlatInverse
public import CRT.Algebraic.Observation.PhaseReadout
public import CRT.Algebraic.Deformation.Results.Minimal

/-!
# Two perturbation ports on the binary witness

A second harness feeds the input channels in reverse order. A candidate
must reproduce mixed pulse contrasts and respect both pure limits.
The meter uses actual scalar evaluations even for nonhomogeneous rivals.
-/

@[expose] public section
noncomputable section
namespace Incidence.BinaryMeter
open Incidence.Pure Radial MvPolynomial ProductWitnessTangent ProjectiveProductPrograms Matrix
variable {N k : ℕ} {δ P : ℝ}

/-- Second output on the perturbed input pins. -/
def target (x z : Fin 2 → ℂ) :=
  eval ![x 0 + z 1,x 1 + z 0] ((binaryWitness true).output 1)

/-- Subtract the two solo readings and restore the common origin. -/
def contrast (x z : Fin 2 → ℂ) := target x z - target x 0 - target 0 z + target 0 0

/-- Simultaneous perturbations recover the bilinear action. -/
theorem response (x z : Fin 2 → ℂ) : contrast x z = x 0 * z 0 + x 1 * z 1 := by
  simp [contrast,target,binaryWitness_output]
  ring

/-- Four reference contrasts in physical wire order. -/
def reference : Sq 2 := of fun i j => contrast (Pi.single i 1) (Pi.single j 1)

/-- The mixed table is forced by the two harnesses. -/
theorem calibrated : reference = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [reference,response,Pi.single_apply]

/-- Demodulate raw phase samples, then difference single and paired pulses. -/
def meter (N : ℕ) (p : TupleProgram 4 k Unit) :=
  (polarMatrix fun x => weightTwo (fun s : Fin N => eval (phase s • x) (p.output ()))).submatrix
    (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin (2+2)) (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin (2+2))

/-- A long enough phase cycle excludes aliasing from any eligible rival. -/
theorem reads (h : 2 < N) (d : 2^k < N) (p : TupleProgram 4 k Unit) :
    meter N p = polar 2 p := by
  simp only [meter,rayRead h d]
  rfl

/-- Test both solo ports as well as all mixed contrasts. -/
def Pass (N : ℕ) (δ P : ℝ) (p : TupleProgram 4 k Unit) :=
  (meter N p).submatrix Sum.inl Sum.inr = reference ∧
    Cap ((meter N p).submatrix Sum.inl Sum.inl) δ ∧
    Cap ((meter N p).submatrix Sum.inr Sum.inr) P

/-- The measured top right determines the other mixed block by symmetry. -/
theorem assemble (p : TupleProgram 4 k Unit)
    (b : (polar 2 p).submatrix Sum.inl Sum.inr = (1 : Sq 2)) :
    polar 2 p = block ((polar 2 p).submatrix Sum.inl Sum.inl) 1
      ((polar 2 p).submatrix Sum.inr Sum.inr) := by
  have s : (polar 2 p).IsSymm := Matrix.ext fun i j =>
    (polarization_isSymm (homogeneousComponent 2 (p.output ()))).apply _ _
  apply Matrix.ext
  rintro (i|i) (j|j)
  · rfl
  · exact congrArg (fun M : Sq 2 => M i j) b
  · exact (s.apply (.inl j) (.inr i)).trans (congrArg (fun M : Sq 2 => M j i) b)
  · rfl

/-- The finite test prices exactly the completion problem. -/
theorem purchase (h : 2 < N) (d : 2^k < N) :
    (∃ p : TupleProgram 4 k Unit, Pass N δ P p) ↔ Buys (1 : Sq 2) k δ P := by
  simp only [Pass,reads h d,calibrated]
  constructor
  · rintro ⟨p,b,c,a⟩
    refine ⟨_,_,ofProgram (p := p) ?_,c,a⟩
    exact assemble p b
  rintro ⟨A,D,f,c,a⟩
  obtain ⟨p,e,_⟩ := (bank A 1 D).mp f
  refine ⟨p,?_⟩
  rw [e]
  exact ⟨rfl,c,a⟩

/-- One product passes exactly above the inclusive half-product threshold. -/
theorem switch (a : 0 < δ) :
    (∃ p : TupleProgram 4 1 Unit, Pass 5 δ P p) ↔ 1 ≤ 2*(δ*P) := by
  rw [purchase (by decide) (by decide),identityPrice (by decide) (by decide) a]
  norm_num

/-- Below threshold, two products pass and every smaller bank fails. -/
theorem buyTwo (a : 0 ≤ δ) (b : 0 ≤ P) (c : 2*(δ*P) < 1) :
    (∃ p : TupleProgram 4 2 Unit, Pass 5 δ P p) ∧
    ∀ k < 2, ∀ p : TupleProgram 4 k Unit, ¬ Pass 5 δ P p := by
  constructor
  · rw [purchase (by decide) (by decide)]
    exact ⟨0,0,free (by simp),fun _ _ => by simpa using a,fun _ _ => by simpa using b⟩
  intro k l p u
  have d : 2^k < 5 := by interval_cases k <;> decide
  have r := identityLower ((purchase (by decide) d).mp ⟨p,u⟩) (by omega) (by decide)
  norm_num at r
  exact c.not_ge r

end Incidence.BinaryMeter
