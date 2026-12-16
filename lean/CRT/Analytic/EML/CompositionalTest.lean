module

public import CRT.Analytic.EML.TruncatedSubstitution
public import CRT.Algebraic.Deformation.StagedObstruction

/-! # Polynomial tests for global holomorphic feasibility -/

@[expose] public section
noncomputable section
namespace Incidence.GermCorrection
open Gluing LinearMap

variable {I U H W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup H] [Module ℂ H]
  [AddCommGroup W] [Module ℂ W]
  (f h : I → ℂ → ℂ) (T : U →ₗ[ℂ] (I → ℂ)) (D : U →ₗ[ℂ] H) (F : U →ₗ[ℂ] W)

/-- Compare the substituted request with the original output jet.
The latter can itself be computed by substitution, as shown below. -/
def Test (n : ℕ) (u : U) (y : I → ℂ) : Prop :=
  ∀ i k, k ≤ n →
    ((truncation (fun t => f i (t + h i 0)) n).comp
      (PortJet.bump n (truncation (h i) n) (T u i) - Polynomial.C (h i 0))).coeff k =
    (PortJet.bump n (truncation (f i ∘ h i) n) (y i)).coeff k

variable (hh : ∀ i, AnalyticAt ℂ (h i) 0) (hf : ∀ i, AnalyticAt ℂ (f i) (h i 0))
  {n : ℕ} (hn : 0 < n)

theorem trunc_shift {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (n : ℕ) (a : ℂ) :
    truncation (shift g n a) n = PortJet.bump n (truncation g n) a := by
  unfold truncation PortJet.bump
  rw [Polynomial.X_pow_mul_C,Polynomial.C_mul_X_pow_eq_monomial,
    Finset.sum_range_succ,Finset.sum_range_succ]
  have eq : ∀ k ∈ Finset.range n, coeff (shift g n a) k = coeff g k := by
    intro k hk
    have e := Finset.mem_range.mp hk
    exact sub_eq_zero.mp ((shift_coeff hg n a k e.le).trans (ite_eq_right e.ne))
  rw [add_assoc,← map_add,add_comm (coeff g n),← sub_eq_iff_eq_add.mp
    ((shift_coeff hg n a n le_rfl).trans (ite_eq_left rfl))]
  exact congrArg (· + _) (Finset.sum_congr rfl fun k hk => by rw [eq k hk])

include hh hf hn in
theorem test_iff (u : U) (y : I → ℂ) : Test f h T n u y ↔ Realizes f h T n u y := by
  have eq (i : I) (k : ℕ) (hk : k ≤ n) :
      ((truncation (fun t => f i (t + h i 0)) n).comp
        (PortJet.bump n (truncation (h i) n) (T u i) - Polynomial.C (h i 0))).coeff k =
      (PortJet.bump n (truncation (f i ∘ h i) n) (response f h T u i)).coeff k := by
    let g := shift (h i) n (T u i)
    have e : g 0 = h i 0 := by simp [g,shift,zero_pow hn.ne']
    have a : AnalyticAt ℂ (f i) (g 0) := e.symm ▸ hf i
    have p := composition a (shift_analytic (hh i) n (T u i)) n k hk
    unfold compose g at p
    rw [show shift (h i) n (T u i) 0 = h i 0 from e,trunc_shift (hh i)] at p
    rw [p,← substitution f h T hh hf hn u i k hk,trunc_coeff _ _ _ hk]
  rw [realizes_iff f h T hh hf hn]
  constructor
  · intro a
    funext i
    have t := (eq i n le_rfl).symm.trans (a i n le_rfl)
    simp [PortJet.bump,Polynomial.X_pow_mul_C,Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial] at t
    exact t
  intro e i k hk
  rw [eq i k hk,e]

/-- The data needed per component are the input polynomial and the centred
outer polynomial. Subtract the unperturbed composition computed from the
same tables. No analytic output oracle is required. -/
def PolynomialTest (outer inner : I → Polynomial ℂ) (n : ℕ) (u : U) (y : I → ℂ) : Prop :=
  ∀ i k, k ≤ n →
    ((outer i).comp (PortJet.bump n (inner i) (T u i) - Polynomial.C ((inner i).coeff 0))).coeff k -
      ((outer i).comp (inner i - Polynomial.C ((inner i).coeff 0))).coeff k =
      if k = n then y i else 0

include hh hf hn in
theorem tables (u : U) (y : I → ℂ) :
    PolynomialTest T (fun i => truncation (fun t => f i (t + h i 0)) n)
      (fun i => truncation (h i) n) n u y ↔ Realizes f h T n u y := by
  rw [← test_iff f h T hh hf hn]
  unfold PolynomialTest Test
  apply forall_congr'
  intro i
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  have c := composition (hf i) (hh i) n k hk
  unfold compose at c
  rw [trunc_coeff _ _ _ (Nat.zero_le _),coeff,c,sub_eq_iff_eq_add,add_comm]
  conv =>
    rhs
    rhs
    rw [PortJet.bump,Polynomial.coeff_add,trunc_coeff _ _ _ hk,
      Polynomial.X_pow_mul_C,Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial,
      Finsupp.single_apply]
  simp only [eq_comm]

def Feasible (n : ℕ) (y : I → ℂ) := ∃ u, D u = 0 ∧ Realizes f h T n u y

include hh hf hn in
theorem staged_criterion :
    (∀ y, Feasible f h T D n y → Feasible f h T F n y →
      Feasible f h T (D.prod F) n y) ↔
    Function.Injective (relax (response f h T) D F).transport := by
  rw [← Gluing.hidden]
  have e (x : U) (y : I → ℂ) (a : Realizes f h T n x y)
      {Z : Type} [AddCommGroup Z] [Module ℂ Z] (M : U →ₗ[ℂ] Z) :
      obstruction (response f h T) M x = 0 ↔ Feasible f h T M n y :=
    matched_iff f h T M hh hf hn x y a
  constructor
  · intro p x
    have a := (realizes_iff f h T hh hf hn x _).mpr rfl
    rw [e x _ a D,e x _ a F,e x _ a (D.prod F)]
    exact p _
  · intro p y d b
    obtain ⟨x,m,a⟩ := d
    exact (e x y a _).mp (p x ((e x y a D).mpr ⟨x,m,a⟩) ((e x y a F).mpr b))

end Incidence.GermCorrection
