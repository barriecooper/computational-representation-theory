module

public import CRT.Analytic.EML.GermCorrection
public import CRT.Algebraic.Deformation.PortMatching

/-! # Matching across a bank of holomorphic components -/

@[expose] public section
noncomputable section
namespace Incidence.GermCorrection

open Gluing
open scoped Polynomial Topology
variable {I U H : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup H] [Module ℂ H]
  (f h : I → ℂ → ℂ) (T : U →ₗ[ℂ] (I → ℂ)) (D : U →ₗ[ℂ] H)

/-- The polynomial signal model for the last coefficient. -/
def response : U →ₗ[ℂ] (I → ℂ) where
  toFun u i := deriv (f i) (h i 0) * T u i
  map_add' := by intros; ext i; simp [mul_add]
  map_smul' := by intros; ext i; simp [mul_left_comm]

/-- The allowed corrections constrain only the new coefficient. Each input
is an actual analytic arc. Outputs retain all previously fixed coefficients. -/
def Realizes (n : ℕ) (u : U) (y : I → ℂ) : Prop :=
  ∃ g : I → ℂ → ℂ, ∀ i, AnalyticAt ℂ (g i) 0 ∧
    (∀ k < n, coeff (g i) k = coeff (h i) k) ∧
    coeff (g i) n - coeff (h i) n = T u i ∧
    ∀ k ≤ n, coeff (f i ∘ g i) k - coeff (f i ∘ h i) k = if k = n then y i else 0

variable (hh : ∀ i, AnalyticAt ℂ (h i) 0) (hf : ∀ i, AnalyticAt ℂ (f i) (h i 0))
  {n : ℕ} (hn : 0 < n)

include hh hf hn in
theorem realizes_iff (u : U) (y : I → ℂ) :
    Realizes f h T n u y ↔ response f h T u = y := by
  constructor
  · rintro ⟨g,e⟩
    funext i
    obtain ⟨hg,low,top,out⟩ := e i
    have eq := out n le_rfl
    rw [triangular hg (hh i) (hf i) hn low n le_rfl,top,ite_eq_left rfl,ite_eq_left rfl] at eq
    exact eq
  · rintro rfl
    refine ⟨fun i => shift (h i) n (T u i),fun i => ?_⟩
    have hg := shift_analytic (hh i) n (T u i)
    have low : ∀ k < n, coeff (shift (h i) n (T u i)) k = coeff (h i) k := by
      intro k hk
      exact sub_eq_zero.mp ((shift_coeff (hh i) n _ k hk.le).trans (ite_eq_right hk.ne))
    have top := (shift_coeff (hh i) n (T u i) n le_rfl).trans (ite_eq_left rfl)
    refine ⟨hg,low,top,fun k hk => ?_⟩
    rw [triangular hg (hh i) (hf i) hn low k hk,top]
    rfl

include hh hf hn in
theorem matched_iff (u : U) (y : I → ℂ) (localLift : Realizes f h T n u y) :
    obstruction (response f h T) D u = 0 ↔ ∃ v, D v = 0 ∧ Realizes f h T n v y := by
  have a := realizes_iff f h T hh hf hn
  rw [vanish,(a u y).mp localLift]
  simp only [a,and_comm]

/-- Truncation into ordinary polynomials, independent of the germ representative. -/
def truncation (g : ℂ → ℂ) (n : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n+1), Polynomial.monomial k (coeff g k)

theorem trunc_coeff (g : ℂ → ℂ) (k m : ℕ) (hk : k ≤ m) :
    (truncation g m).coeff k = coeff g k := by
  simp [truncation,Polynomial.coeff_monomial,Finsupp.single_apply, Nat.lt_succ_of_le hk]

include hh hf hn in
theorem substitution (u : U) (i : I) (k : ℕ) (hk : k ≤ n) :
    (truncation (f i ∘ shift (h i) n (T u i)) n).coeff k =
    (PortJet.bump n (truncation (f i ∘ h i) n) (response f h T u i)).coeff k := by
  have low : ∀ j < n, coeff (shift (h i) n (T u i)) j = coeff (h i) j := by
    intro j hj
    exact sub_eq_zero.mp ((shift_coeff (hh i) n _ j hj.le).trans (ite_eq_right hj.ne))
  have e := triangular (shift_analytic (hh i) n (T u i)) (hh i) (hf i) hn low k hk
  rw [shift_coeff (hh i) n _ n le_rfl,ite_eq_left rfl] at e
  rw [trunc_coeff _ _ _ hk,PortJet.bump,Polynomial.coeff_add,trunc_coeff _ _ _ hk,
    Polynomial.X_pow_mul_C,Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial,
    Finsupp.single_apply]
  simpa [response,eq_comm,add_comm] using sub_eq_iff_eq_add.mp e

end Incidence.GermCorrection
