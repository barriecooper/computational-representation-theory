module

public import CRT.Algebraic.Observation.RadialObserver
public import CRT.Algebraic.Deformation.Lifting.TruncatedMultiplication

/-!
# Stable finite extraction on rays

Use the same character as cyclic multiplication. The complete eligible
degree bound prevents higher terms from aliasing into degree two.
-/

@[expose] public section
noncomputable section
namespace Incidence.Radial
open BilinearTensor MvPolynomial ProjectiveProductPrograms MELMultivariateFiltration
variable {N n k : ℕ}

/-- Common input phase for all active coordinates. -/
def phase (s : Fin N) := root N ^ s.val

/-- Unit modulus of the sampling phases. -/
theorem phaseNorm (s : Fin N) : ‖phase s‖ = 1 := by simp [phase,norm_pow,root_norm]

private theorem moment (h : 2 < N) {m : ℕ} (a : m < N) :
    ∑ s : Fin N, phase s ^ (N-2) * phase s ^ m = if m = 2 then (N : ℂ) else 0 := by
  have d : N ∣ N-2+m ↔ m = 2 := by
    constructor
    · rintro ⟨l,e⟩
      have b : l < 2 := by
        by_contra! g
        have := Nat.mul_le_mul_left N g
        omega
      interval_cases l <;> simp at e <;> omega
    rintro rfl
    exact ⟨1,by omega⟩
  simp only [← d]
  rw [← root_sum _ _ (by omega)]
  apply Finset.sum_congr rfl
  intro s _
  rw [phase,← pow_add,← pow_mul,mul_comm, pow_mul]

/-- Character extraction of the second coefficient. -/
theorem recover (h : 2 < N) (p : Polynomial ℂ) (a : p.natDegree < N) :
    ∑ s : Fin N, phase s ^ (N-2) * p.eval (phase s) = (N : ℂ) * p.coeff 2 := by
  simp only [Polynomial.eval_eq_sum_range' a,Finset.mul_sum]
  rw [Finset.sum_comm]
  have e (i) (hi : i ∈ Finset.range N) :
      ∑ s : Fin N, phase s ^ (N-2) * (p.coeff i * phase s ^ i) =
        if i = 2 then (N : ℂ) * p.coeff i else 0 := by
    calc
      _ = (∑ s : Fin N, phase s ^ (N-2) * phase s ^ i) * p.coeff i := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [moment h (Finset.mem_range.mp hi)]; split <;> simp
  rw [Finset.sum_congr rfl e]
  simp [h]

private theorem rayTwo (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    (ray p x).coeff 2 = eval x (homogeneousComponent 2 p) := by
  simp only [ray,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,
    Finset.sum_ite_eq,Finset.mem_range]
  split
  · rfl
  rw [homogeneousComponent_eq_zero _ _ (by omega),map_zero]

/-- Bound a polar contrast by the maximum error of observed differences.
The two directions use the same phase, so constant offsets cancel. -/
theorem contrast (h : 2 < N) (a : 2^k < N) (p : TupleProgram n k Unit)
    (x y : Fin n → ℂ) (b : ℂ) (δ : ℝ)
    (e : ∀ s : Fin N, ‖eval (phase s • x) (p.output ()) -
      eval (phase s • y) (p.output ()) - phase s ^ 2 * b‖ ≤ δ) :
    ‖eval x (homogeneousComponent 2 (p.output ())) -
      eval y (homogeneousComponent 2 (p.output ())) - b‖ ≤ δ := by
  let f := p.output ()
  have d : f.totalDegree ≤ 2^k := p.program.output_degree_le (p.readout ())
  have r (z : Fin n → ℂ) := recover h (ray f z) ((ray_degree _ _).trans_lt (d.trans_lt a))
  have u : (N : ℝ) > 0 := by exact_mod_cast (show N > 0 by omega)
  let g (s : Fin N) := phase s ^ (N-2) *
    (eval (phase s • x) f - eval (phase s • y) f - phase s ^ 2 * b)
  have c : ‖∑ s, g s‖ ≤ (N : ℝ)*δ := by
    apply (norm_sum_le _ _).trans
    have w (s : Fin N) : ‖g s‖ ≤ δ := by
      rw [show g s = _ from rfl,norm_mul,norm_pow,phaseNorm,one_pow,one_mul]
      exact e s
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => w i)
  have j := moment h h
  simp only [↓reduceIte] at j
  have eq : ∑ s, g s = (N : ℂ) * (eval x (homogeneousComponent 2 f) -
      eval y (homogeneousComponent 2 f) - b) := by
    simp only [g,mul_sub,Finset.sum_sub_distrib,← ray_eval,← mul_assoc,r x,r y,
      ← Finset.sum_mul,j,rayTwo]
  rw [eq,norm_mul,Complex.norm_natCast] at c
  exact (mul_le_mul_iff_right₀ u).mp c


/-- Frequencies two and N+2 coincide on this grid. -/
theorem aliasTwo (h : 0 < N) (s : Fin N) : phase s ^ (N+2) = phase s ^ 2 := by
  rw [pow_add,phase,← pow_mul,Nat.mul_comm s.val N,pow_mul,(root_pow_eq_one N N h.ne').mpr dvd_rfl,
    one_pow,one_mul]


/-- Normalized weight-two statistic of raw scalar readings. -/
def weightTwo (y : Fin N → ℂ) :=
  (∑ s, phase s ^ (N-2) * y s) / (N : ℂ)

/-- Unit operator norm bound for measurement errors in the maximum norm. -/
theorem weightError (h : 0 < N) (y z : Fin N → ℂ) (δ : ℝ)
    (e : ∀ s, ‖y s - z s‖ ≤ δ) : ‖weightTwo y - weightTwo z‖ ≤ δ := by
  rw [weightTwo,weightTwo,← sub_div,← Finset.sum_sub_distrib,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by exact_mod_cast h),mul_comm δ]
  apply (norm_sum_le _ _).trans
  have a (s : Fin N) : ‖phase s ^ (N-2) * y s - phase s ^ (N-2) * z s‖ ≤ δ := by
    rw [← mul_sub,norm_mul,norm_pow,phaseNorm,one_pow,one_mul]
    exact e s
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun s _ => a s)

/-- Evaluate the quadratic component from a finite survey. -/
theorem rayRead (h : 2 < N) (a : 2^k < N) (p : TupleProgram n k Unit) (x : Fin n → ℂ) :
    weightTwo (fun s : Fin N => eval (phase s • x) (p.output ())) =
      eval x (homogeneousComponent 2 (p.output ())) := by
  have d : (p.output ()).totalDegree ≤ 2^k := p.program.output_degree_le (p.readout ())
  have r := recover h (ray (p.output ()) x) ((ray_degree _ _).trans_lt (d.trans_lt a))
  simp only [ray_eval,rayTwo] at r
  rw [weightTwo,r,mul_div_cancel_left₀ _ (by exact_mod_cast (show N ≠ 0 by omega))]

end Incidence.Radial
