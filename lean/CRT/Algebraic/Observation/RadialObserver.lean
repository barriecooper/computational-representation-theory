module

public import CRT.Algebraic.Deformation.Lifting.QuadraticRank
public import CRT.Algebraic.Observation.Transcript

/-!
# Exact observer changes on a union of lines

Use `realize` to pass from local readings to a simultaneous homogeneous
completion. The observing program itself need not respect degree or depth.
`finiteTests` specifies how many scales suffice at a fixed budget.
-/

@[expose] public section
noncomputable section
namespace Incidence.Radial
open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration
  ProjectiveProductPrograms ProductWitnessTangent Transcript
variable {I J : Type} {n m k : ℕ}

/-- One shared observer, correct at every scale. The label is hidden. -/
def Buys (v : I → Fin n → ℂ) (f : Fin m → I → ℂ) (k : ℕ) :=
  Computes (fun p : I × ℂ => p.2 • v p.1) (fun p i => p.2^2 * f i p.1) k

/-- Sample the homogeneous expansion along a single direction. -/
def ray (p : Polynomials n) (x : Fin n → ℂ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (p.totalDegree+1),
    Polynomial.C (eval x (homogeneousComponent i p)) * Polynomial.X^i

/-- Evaluation of the univariate restriction. -/
theorem ray_eval (p : Polynomials n) (x : Fin n → ℂ) (t : ℂ) :
    (ray p x).eval t = eval (t • x) p := by
  unfold ray
  rw [Polynomial.eval_finsetSum]
  conv_rhs => rw [← sum_homogeneousComponent p, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(homogeneousComponent_isHomogeneous i p).eval_smul]
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]; ring

/-- No total degree increase on a ray. -/
theorem ray_degree (p : Polynomials n) (x : Fin n → ℂ) :
    (ray p x).natDegree ≤ p.totalDegree := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by
    rw [Polynomial.natDegree_X_pow]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hi))

/-- Any exact match on a line fixes the quadratic trace, even if the
program cancels higher coefficients only on that line. -/
theorem extract {p : Polynomials n} {x : Fin n → ℂ} {y : ℂ}
    (e : ∀ t : ℂ, eval (t • x) p = t^2*y) :
    eval x (homogeneousComponent 2 p) = y := by
  have h : ray p x = Polynomial.C y * Polynomial.X^2 := by
    apply Polynomial.funext
    intro t
    rw [ray_eval,e]
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]; ring
  have a := congrArg (fun q : Polynomial ℂ => q.coeff 2) h
  simp only [ray,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,
    Finset.sum_ite_eq,Finset.mem_range,↓reduceIte] at a
  split at a
  · exact a
  · rw [homogeneousComponent_eq_zero _ _ (by omega),map_zero]
    exact a

/-- A homogeneous completion with a common span of rank-two quadrics. -/
def Completion (v : I → Fin n → ℂ) (f : Fin m → I → ℂ) (k : ℕ) :=
  ∃ F : Fin m → Polynomials n, (∀ i, (F i).IsHomogeneous 2) ∧
    (∀ i j, eval (v j) (F i) = f i j) ∧
    SharedQuadraticBudget (Submodule.span ℂ (Set.range F)) k

/-- Local-to-global test for a whole output tuple. -/
theorem realize (v : I → Fin n → ℂ) (f : Fin m → I → ℂ) :
    Buys v f k ↔ Completion v f k := by
  constructor
  · rintro ⟨p,F,h,e⟩
    obtain ⟨q,hq⟩ := tuple_of_mem_span p F h
    obtain ⟨w,hw⟩ := quadratic_projection_attainable q
    rw [hq] at hw
    let G := fun i => homogeneousComponent 2 (F i)
    have hg (i) : (G i).IsHomogeneous 2 := homogeneousComponent_isHomogeneous _ _
    refine ⟨G,hg,fun i j => extract (fun t => e (j,t) i),?_⟩
    have a := (quadratic_tuple_iff_shared_budget G (t := k)
      (fun i => (hg i).totalDegree_le)).mp ⟨w,hw⟩
    simpa only [homogeneousComponent_eq_self (hg _)] using a
  · rintro ⟨F,h,e,b⟩
    obtain ⟨p,hp⟩ := (quadratic_tuple_iff_shared_budget F (t := k)
      (fun i => (h i).totalDegree_le)).mpr (by simpa only [homogeneousComponent_eq_self (h _)])
    refine ⟨p.program,F,fun i => (p.program.mem_span_iff _).mpr
      ⟨p.readout i,congrFun hp i⟩,?_⟩
    intro x i
    rw [(h i).eval_smul,e]

/-- A finite test equivalent to the continuum promise at this budget. -/
theorem finiteTests [Fintype J] (v : I → Fin n → ℂ) (f : Fin m → I → ℂ)
    (s : J → ℂ) (inj : Function.Injective s) (size : max (2^k) 2 < Fintype.card J) :
    Computes (fun p : I × J => s p.2 • v p.1) (fun p i => (s p.2)^2 * f i p.1) k ↔
      Buys v f k := by
  constructor
  · rintro ⟨p,F,h,e⟩
    refine ⟨p,F,h,?_⟩
    rintro ⟨j,t⟩ i
    have d : (F i).totalDegree ≤ 2^k := by
      obtain ⟨g,hg⟩ := (p.mem_span_iff _).mp (h i)
      rw [← hg]
      exact p.output_degree_le g
    have a : ray (F i) (v j) = Polynomial.C (f i j) * Polynomial.X^2 := by
      apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ inj
      · intro l
        rw [ray_eval]
        simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
        rw [mul_comm]
        exact e (j,l) i
      · apply lt_of_le_of_lt (max_le_max ((ray_degree _ _).trans d) _) size
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    change eval (t • v j) (F i) = t^2 * f i j
    rw [← ray_eval,a]
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]; ring
  · rintro ⟨p,F,h,e⟩
    exact ⟨p,F,h,fun x i => e (x.1,s x.2) i⟩

end Incidence.Radial
