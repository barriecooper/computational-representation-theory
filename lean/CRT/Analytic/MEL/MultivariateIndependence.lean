module

public import CRT.Analytic.MEL.ExponentialFiltration
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

namespace Incidence

open Set Complex
open scoped BigOperators Topology

abbrev MELCoordinates (r : ℕ) := Fin r → ℂ

/-- Independence with multivariate polynomial coefficients and joint entire exponents. -/
def MultivariatePolynomialExponentialIndependence (r : ℕ) : Prop :=
  ∀ (m : ℕ) (p : Fin m → MvPolynomial (Fin r) ℂ) (g : Fin m → MELCoordinates r → ℂ),
    (∀ i, Differentiable ℂ (g i)) → Function.Injective g → (∀ i, g i 0 = 0) →
    (∀ z, ∑ i, MvPolynomial.eval z (p i) * Complex.exp (g i z) = 0) → ∀ i, p i = 0

namespace MELMultivariate

/-- Restrict a polynomial to the complex line through the origin in direction v. -/
noncomputable def linePolynomial (v : MELCoordinates r) :
    MvPolynomial (Fin r) ℂ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (v i) * Polynomial.X)

theorem linePolynomial_eval (p : MvPolynomial (Fin r) ℂ) (v : MELCoordinates r) (t : ℂ) :
    (linePolynomial v p).eval t = MvPolynomial.eval (t • v) p := by
  change Polynomial.evalRingHom t (MvPolynomial.eval₂Hom Polynomial.C _ p) = _
  rw [MvPolynomial.map_eval₂Hom]
  have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by
    ext c
    simp
  rw [hC]
  have hv : (fun i => Polynomial.evalRingHom t (Polynomial.C (v i) * Polynomial.X)) = t • v := by
    funext i
    change (Polynomial.C (v i) * Polynomial.X).eval t = t * v i
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm]
  rw [hv]
  rfl

theorem entire_eq_of_open {f g : MELCoordinates r → ℂ} {U : Set (MELCoordinates r)}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (ho : IsOpen U) (hn : U.Nonempty)
    (he : EqOn f g U) : f = g := by
  obtain ⟨a, ha⟩ := hn
  funext z
  let line : ℂ → MELCoordinates r := fun t => a + t • (z - a)
  have hd : Differentiable ℂ line := (differentiable_const a).add (differentiable_id.smul_const _)
  have h0 : line 0 = a := by simp [line]
  have h1 : line 1 = z := by simp [line]
  have hU : ∀ᶠ t in 𝓝 (0 : ℂ), line t ∈ U :=
    hd.continuous.continuousAt (ho.mem_nhds (h0.symm ▸ ha))
  have hfg : f ∘ line =ᶠ[𝓝 (0 : ℂ)] g ∘ line :=
    hU.mono fun _ hy => he hy
  have heq : AnalyticOnNhd ℂ (f ∘ line) univ := fun t _ => (hf.comp hd).analyticAt t
  have heq' : AnalyticOnNhd ℂ (g ∘ line) univ := fun t _ => (hg.comp hd).analyticAt t
  have h := congrFun (heq.eq_of_eventuallyEq heq' hfg) 1
  simpa only [Function.comp_apply, h1] using h

theorem polynomial_differentiable (p : MvPolynomial (Fin r) ℂ) :
    Differentiable ℂ (fun z => MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using (differentiable_const c :
      Differentiable ℂ (fun _ : MELCoordinates r => c))
  | add p q hp hq => simpa only [map_add, Pi.add_def] using hp.add hq
  | mul_X p i hp =>
    simpa only [map_mul, MvPolynomial.eval_X, Pi.mul_def] using
      hp.mul (differentiable_apply i)

private theorem dense_ne {f g : MELCoordinates r → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hne : f ≠ g) :
    Dense {z | f z ≠ g z} := by
  apply dense_iff_inter_open.mpr
  intro U ho hn
  by_contra h
  apply hne (entire_eq_of_open hf hg ho hn ?_)
  intro z hz
  by_contra hfg
  exact h ⟨z, hz, hfg⟩

private theorem common_point {ι : Type*} [Fintype ι] (S : ι → Set (MELCoordinates r))
    (hopen : ∀ i, IsOpen (S i)) (hdense : ∀ i, Dense (S i)) : ∃ v, ∀ i, v ∈ S i := by
  classical
  have h (a : Finset ι) : Dense {z | ∀ i ∈ a, z ∈ S i} := by
    induction a using Finset.induction_on with
    | empty => simp
    | @insert i a hi ih =>
      have he : {z | ∀ j ∈ insert i a, z ∈ S j} = S i ∩ {z | ∀ j ∈ a, z ∈ S j} := by
        ext z
        simp
      rw [he]
      exact (hdense i).inter_of_isOpen_left ih (hopen i)
  obtain ⟨v, hv⟩ := (h Finset.univ).nonempty
  exact ⟨v, fun i => hv i (Finset.mem_univ i)⟩

/-- The existing one-variable premise suffices in every finite dimension.
Normalization lets us distinguish restrictions by testing at t = 1. -/
theorem independence_of_univariate (hB : PolynomialExponentialIndependence) (r : ℕ) :
    MultivariatePolynomialExponentialIndependence r := by
  classical
  intro m p g hd hi h0 hsum k
  by_contra hpk
  have hep : (fun z => MvPolynomial.eval z (p k)) ≠ (fun _ => 0) := by
    intro e
    apply hpk
    exact MvPolynomial.funext fun z => by simpa using congrFun e z
  let S : Option (Fin m × Fin m) → Set (MELCoordinates r)
    | none => {v | MvPolynomial.eval v (p k) ≠ 0}
    | some (i,j) => if i = j then univ else {v | g i v ≠ g j v}
  obtain ⟨v, hv⟩ := common_point S (fun i => by
    cases i with
    | none => exact isOpen_ne_fun (polynomial_differentiable _).continuous continuous_const
    | some ij =>
      rcases ij with ⟨i,j⟩
      by_cases h : i = j
      · simp [S, h]
      · simpa [S, h] using isOpen_ne_fun (hd i).continuous (hd j).continuous)
    (fun i => by
      cases i with
      | none => exact dense_ne (polynomial_differentiable _) (differentiable_const _) hep
      | some ij =>
        rcases ij with ⟨i,j⟩
        by_cases h : i = j
        · simp [S, h]
        · simpa [S, h] using dense_ne (hd i) (hd j) (fun e => h (hi e)))
  have hgi : Function.Injective (fun (i : Fin m) (t : ℂ) => g i (t • v)) := by
    intro i j he
    by_contra h
    have hh : g i v ≠ g j v := by simpa [S, h] using hv (some (i,j))
    exact hh (by simpa using congrFun he (1 : ℂ))
  have hz := hB m (fun i => linePolynomial v (p i)) (fun i t => g i (t • v))
    (fun i => (hd i).comp (differentiable_id.smul_const v)) hgi
    (fun i => by simpa using h0 i)
    (fun t => by simpa only [linePolynomial_eval] using hsum (t • v)) k
  have he := linePolynomial_eval (p k) v 1
  rw [hz, Polynomial.eval_zero, one_smul] at he
  exact hv none he.symm

#print axioms independence_of_univariate

end MELMultivariate
end Incidence
