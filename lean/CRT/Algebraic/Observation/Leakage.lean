module

public import CRT.Algebraic.Observation.PrefixBank
public import CRT.Algebraic.Observation.PhaseReadout

/-!
# Finite observation and leakage

Compare a pair reading with a private-axis reading at the same phase.
The diagonal calibration is exact. Above the diagonal test unit inputs.
Below it inject just one forbidden hub coordinate at scale η.
-/

@[expose] public section
noncomputable section
namespace Incidence.Triangular
open Radial ProductWitnessTangent ProjectiveProductPrograms MvPolynomial
variable {n k N : ℕ} {η τ : ℝ}

/-- Private axis in the second block. -/
def axis (j : Fin n) : Fin (n+n) → ℂ := Pi.single (Fin.natAdd n j) 1

/-- One scaled hub axis and one unit private axis. -/
def pair (i j : Fin n) (a : ℝ) : Fin (n+n) → ℂ :=
  (a : ℂ) • Pi.single (Fin.castAdd n i) 1 + axis j

private theorem mixed (p : TupleProgram (n+n) k Unit) (z : Null n p)
    (i j : Fin n) (a : ℝ) :
    eval (pair i j a) (homogeneousComponent 2 (p.output ())) -
      eval (axis j) (homogeneousComponent 2 (p.output ())) = (a : ℂ) * table n p i j := by
  let M := quadraticPolarization (p.output ())
  have sym : M.IsSymm := polarization_isSymm _
  have e : M (Fin.castAdd n i) (Fin.castAdd n i) = 0 :=
    congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i i) z
  have h : matrixQuadratic M = homogeneousComponent 2 (p.output ()) :=
    matrixQuadratic_polarization (homogeneousComponent_isHomogeneous _ _)
  rw [← h]
  change _ = (a : ℂ) * M (Fin.castAdd n i) (Fin.natAdd n j)
  simp [pair,axis,matrixQuadratic,Pi.single_apply,add_mul,mul_add,Finset.sum_add_distrib,
    e,sym.apply (Fin.castAdd n i) (Fin.addNat j n)]
  ring

/-- Measured contrast error. Each phase needs one pair reading and one
private-axis reading, which can be reused across the column. -/
def Probe (N : ℕ) (p : TupleProgram (n+n) k Unit)
    (i j : Fin n) (a : ℝ) (b : ℂ) (δ : ℝ) :=
  ∀ s : Fin N, ‖eval (phase s • pair i j a) (p.output ()) -
    eval (phase s • axis j) (p.output ()) - phase s ^ 2 * b‖ ≤ δ

/-- Exact diagonal contrast, prefix tolerance and single-coordinate leakage. -/
structure Survey (n N : ℕ) (p : TupleProgram (n+n) k Unit) (η τ : ℝ) : Prop where
  /-- Exact hub promise. -/
  zero : Null n p
  /-- Exact diagonal normalization at sampled phases. -/
  diag : ∀ i : Fin n, Probe N p i i 1 1 0
  /-- Allowed pairs. -/
  upper : ∀ i j : Fin n, i < j → Probe N p i j 1 0 τ
  /-- One forbidden coordinate at a time. -/
  lower : ∀ i j : Fin n, j < i → Probe N p i j η 0 τ

private theorem readProbe (a : 2 < N) (d : 2^k < N) (p : TupleProgram (n+n) k Unit)
    (z : Null n p) {i j : Fin n} {x δ : ℝ} {b : ℂ} (e : Probe N p i j x b δ) :
    ‖(x : ℂ) * table n p i j - b‖ ≤ δ := by
  rw [← mixed p z]
  exact contrast a d p _ _ _ _ e

private theorem sendProbe (p : TupleProgram (n+n) k Unit) (z : Null n p)
    (h : (p.output ()).IsHomogeneous 2) {i j : Fin n} {x δ : ℝ} {b : ℂ}
    (e : ‖(x : ℂ) * table n p i j - b‖ ≤ δ) : Probe N p i j x b δ := by
  intro s
  have m := mixed p z i j x
  rw [homogeneousComponent_eq_self h] at m
  rw [h.eval_smul,h.eval_smul,← mul_sub,← mul_sub,m,norm_mul,norm_pow,phaseNorm,
    one_pow,one_mul]
  exact e

/-- An exact finite-value decision, valid at one common sample count
for every rival with degree bound strictly below that count. -/
theorem measured (a : 2 < N) (d : 2^k < N) (l : 0 < η) :
    (∃ p : TupleProgram (n+n) k Unit, Survey n N p η τ) ↔
      ∃ M : Matrix (Fin n) (Fin n) ℂ, M.rank ≤ k ∧ Control M τ (τ/η) := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨table n p,tableRank p h.zero,?_,?_,?_⟩
    · intro i
      simpa [sub_eq_zero] using norm_le_zero_iff.mp (readProbe a d p h.zero (h.diag i))
    · intro i j b
      simpa using readProbe a d p h.zero (h.upper i j b)
    intro i j b
    rw [le_div_iff₀ l,mul_comm]
    simpa [norm_mul,abs_of_pos l] using readProbe a d p h.zero (h.lower i j b)
  rintro ⟨M,r,c⟩
  obtain ⟨p,z,e,h,_⟩ := implement r
  refine ⟨p,z,fun i => sendProbe p z h ?_,fun i j b => sendProbe p z h ?_,
    fun i j b => sendProbe p z h ?_⟩
  · simp [e,c.diag]
  · simpa [e] using c.upper i j b
  · rw [e,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos l,mul_comm]
    exact (le_div_iff₀ l).mp (c.lower i j b)

/-- A cap rejection using only sampled contrasts and exact hub data. -/
theorem leakageLower (a : 2 < N) (d : 2^k < N) (l : 0 < η) (u : η ≤ τ)
    (v : τ ≤ 1) (kn : k ≤ n) (p : TupleProgram (n+n) k Unit)
    (h : Survey n N p η τ) : η^k ≤ cost n * τ^n := by
  obtain ⟨M,r,b⟩ := (measured a d l).mp ⟨p,h⟩
  have g := obstruction b r kn (l.le.trans u) v
  rw [max_eq_right ((one_le_div l).mpr u),div_pow,← mul_div_assoc,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity),one_mul,mul_assoc,← pow_add,Nat.add_sub_of_le kn] at g
  exact g

/-- Achieve leakage t^n and error C t^k together at any sample count
above the degree threshold. -/
theorem leakageUpper (a : 2 < N) (d : 2^k < N) (q : k ≤ n) (b : 0 < k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ p : TupleProgram (n+n) k Unit, Survey n N p (t^n) (C*t^k) := by
  obtain ⟨C,c,w⟩ := constants n k
  refine ⟨C,c,fun t l u => (measured a d (pow_pos l n)).mpr
    ⟨_,cyclicRank n b t,?_⟩⟩
  have eq : C*t^k/t^n = C/t^(n-k) := by
    rw [div_eq_div_iff (by positivity) (by positivity),mul_assoc,← pow_add,Nat.add_sub_of_le q]
  rw [eq]
  exact cyclicBound q l u (zero_le_one.trans c) w


/-- A finite calibration test for the hub hypothesis, even when the
program is not homogeneous. Axis and pair readings are reusable. -/
theorem calibration (a : 2 < N) (d : 2^k < N) (p : TupleProgram (n+n) k Unit) :
    let f := fun x : Fin (n+n) → ℂ =>
      weightTwo (fun s : Fin N => eval (phase s • x) (p.output ()))
    Null n p ↔ ∀ i j : Fin n, polarMatrix f (Fin.castAdd n i) (Fin.castAdd n j) = 0 := by
  dsimp only
  simp only [polarMatrix,rayRead a d]
  exact ⟨fun h i j => congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j) h,
    fun h => Matrix.ext h⟩

end Incidence.Triangular
