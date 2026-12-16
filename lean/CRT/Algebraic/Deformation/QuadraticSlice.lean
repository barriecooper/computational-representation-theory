module

public import CRT.Algebraic.Deformation.FinalProductClosure

/-! # A parabolic slice of the two-product locus and its second-order obstruction -/

@[expose] public section

namespace Incidence.ProductWitnessTangent.FourthPower
open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
noncomputable section

/-- The first readout is allowed an independent cubic correction. -/
def slice (s c : ℂ) : Fin 2 → Polynomials 1 :=
  ![X 0 ^ 2 + s • X 0 ^ 4 + c • X 0 ^ 3, X 0 ^ 4 + s • X 0 ^ 3]

def bend (s : ℂ) : TupleProgram 1 2 (Fin 2) :=
  ⟨(Program.empty.push (inputForm 0 0) (inputForm 0 0)).push (registerForm 0)
    (registerForm 0 + s • inputForm 1 0),![registerForm 1 + s • registerForm 0,registerForm 0]⟩

def fill (s c : ℂ) : TupleProgram 1 3 (Fin 2) :=
  ⟨three.program,![registerForm 2 + s • registerForm 1 + c • registerForm 0,
    registerForm 1 + s • registerForm 0]⟩

private theorem scaled (c : ℂ) (f : AffineForm r n) (v : Fin n → Polynomials r) :
    (c • f).eval v = c • f.eval v := by
  simp [AffineForm.eval, smul_smul, Finset.smul_sum, Pi.smul_apply]

theorem bend_output (s : ℂ) : (bend s).output = slice s (s^2) := by
  funext i
  fin_cases i <;> simp [bend,TupleProgram.output,Program.output,Program.registers,
    scaled,slice,smul_eq_C_mul] <;> ring

theorem fill_output (s c : ℂ) : (fill s c).output = slice s c := by
  funext i
  fin_cases i <;> simp [fill,three,two,TupleProgram.output,Program.output,Program.registers,
    scaled,slice,smul_eq_C_mul,show ∀ (a : Polynomials 1) (v : Fin 2 → Polynomials 1),
      Fin.cons (α := fun _ => Polynomials 1) a v (2 : Fin 3) = v 1 from fun _ _ => rfl] <;> ring

def outputs (t : ℕ) : Set Coords :=
  {z | ∃ p : TupleProgram 1 t (Fin 2), z = coords p.output}

theorem rank_one {z : Coords} (h : z ∈ closure (outputs 2)) :
    z 0 3 * z 1 4 = z 0 4 * z 1 3 := by
  have closed : IsClosed {a : Coords | a 0 3 * a 1 4 = a 0 4 * a 1 3} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ closed h
  rintro z ⟨p,rfl⟩
  let f := (lcoeff ℂ (Finsupp.single (0 : Fin 1) 3))
  let g := (lcoeff ℂ (Finsupp.single (0 : Fin 1) 4))
  change f (p.output 0) * g (p.output 1) = g (p.output 0) * f (p.output 1)
  have hf : High 1 f := high_power _ _ (by decide)
  have hg : High 1 g := high_power _ _ (by decide)
  simp only [TupleProgram.output,high_readout f hf,high_readout g hg]
  ring

theorem entries (s c : ℂ) :
    coords (slice s c) 0 3 = c ∧ coords (slice s c) 0 4 = s ∧
    coords (slice s c) 1 3 = s ∧ coords (slice s c) 1 4 = 1 := by
  have diff (a b : ℕ) (ne : a ≠ b) :
      Finsupp.single (0 : Fin 1) a ≠ Finsupp.single 0 b :=
    fun eq => ne (by simpa using DFunLike.congr_fun eq 0)
  simp [coords,slice,coeff_X_pow,diff 2 3 (by decide),
    diff 4 3 (by decide),diff 2 4 (by decide),diff 3 4 (by decide)]

theorem parabola (s c : ℂ) :
    coords (slice s c) ∈ closure (outputs 2) ↔ c = s^2 := by
  constructor
  · intro h
    obtain ⟨e,f,g,j⟩ := entries s c
    simpa [e,f,g,j,pow_two] using rank_one h
  rintro rfl
  exact subset_closure (show coords (slice s (s^2)) ∈ outputs 2 from
    ⟨bend s,by rw [bend_output]⟩)

theorem sharp (s c : ℂ) :
    IsLeast {t | coords (slice s c) ∈ closure (outputs t)} (if c = s^2 then 2 else 3) := by
  constructor
  · split
    · exact (parabola s c).mpr (by assumption)
    exact subset_closure (show coords (slice s c) ∈ outputs 3 from ⟨fill s c,by rw [fill_output]⟩)
  intro t h
  have lo : 2 ≤ t := by
    by_contra! lt
    have bound : 2^t < 4 := by
      obtain rfl|rfl : t = 0 ∨ t = 1 := by omega
      all_goals decide
    have closed : IsClosed {z : Coords | z 1 4 = 0} := isClosed_eq (by fun_prop) continuous_const
    have sub : outputs t ⊆ {z : Coords | z 1 4 = 0} := by
      rintro z ⟨p,rfl⟩
      exact high_power (0 : Fin 1) 4 bound _ (p.program.output_degree_le (p.readout 1))
    have bad : coords (slice s c) 1 4 = 0 := closure_minimal sub closed h
    rw [(entries s c).2.2.2] at bad
    exact one_ne_zero bad
  split
  · exact lo
  by_contra! lt
  have e : t = 2 := by omega
  subst t
  exact (by assumption : c ≠ s^2) ((parabola s c).mp h)

def slope : Direction 1 2 (Fin 2) :=
  (Fin.lastCases (0,inputForm 1 0) (fun _ => (0,0)),![registerForm 0,0])

theorem slope_realized : J two slope = ![X 0 ^ 4,X 0 ^ 3] := by
  have e : slope.1.prefix = 0 := by
    funext i
    fin_cases i
    rfl
  have b : slope.1 (Fin.last 1) = (0,inputForm 1 0) := rfl
  funext i
  rw [J_apply]
  simp only [two,registerDerivative_push,e,map_zero,b]
  fin_cases i <;> simp [slope,Program.registers] <;> ring

/-- For any polynomial family of the four high coefficients, even with
unrelated limiting implementations at each scalar, the indicated tangent
forces a cubic coefficient at order two in the first output. -/
theorem forced_second (a b c d : Polynomial ℂ)
    (family : ∀ s : ℂ, ∃ z ∈ closure (outputs 2),
      z 0 3 = a.eval s ∧ z 0 4 = b.eval s ∧ z 1 3 = c.eval s ∧ z 1 4 = d.eval s)
    (a0 : a.coeff 0 = 0) (b0 : b.coeff 0 = 0) (c0 : c.coeff 0 = 0) (d0 : d.coeff 0 = 1)
    (a1 : a.coeff 1 = 0) :
    a.coeff 2 = b.coeff 1 * c.coeff 1 := by
  have e : a*d = b*c := by
    apply Polynomial.funext
    intro s
    obtain ⟨z,h,ha,hb,hc,hd⟩ := family s
    rw [Polynomial.eval_mul,Polynomial.eval_mul,← ha,← hb,← hc,← hd]
    exact rank_one h
  have k := congrArg (fun p : Polynomial ℂ => p.coeff 2) e
  simpa [Polynomial.coeff_mul,Finset.Nat.antidiagonal_succ,a0,b0,c0,d0,a1] using k

end
end Incidence.ProductWitnessTangent.FourthPower
