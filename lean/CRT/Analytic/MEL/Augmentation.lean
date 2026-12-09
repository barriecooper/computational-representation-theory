module

public import CRT.Analytic.MEL.Degree

@[expose] public section

namespace Incidence.MELFiltration

open Complex Polynomial
open scoped BigOperators

noncomputable def coefficientSum (c : Coefficients) : Polynomial ℂ :=
  c.sum fun _ p => p

/-- The finite evaluation and its augmentation share the same normalized support. -/
def Augments (f : Functions) (p : Polynomial ℂ) : Prop :=
  ∃ c : Coefficients, (∀ g ∈ c.support, Differentiable ℂ g ∧ g 0 = 0) ∧
    evaluate c = f ∧ coefficientSum c = p

theorem HasRep.augments {W : Submodule ℂ Functions} {d : ℕ} {f : Functions}
    (h : HasRep W d f) : ∃ p, Augments f p := by
  obtain ⟨c, h, _, he⟩ := h
  exact ⟨coefficientSum c, c, fun g hg => (h g (Finsupp.mem_support_iff.mp hg)).2, he, rfl⟩

theorem Augments.unique (hB : PolynomialExponentialIndependence)
    {f : Functions} {p q : Polynomial ℂ} (hp : Augments f p) (hq : Augments f q) : p = q := by
  obtain ⟨c, hc, hcf, rfl⟩ := hp
  obtain ⟨d, hd, hdf, rfl⟩ := hq
  rw [evaluate_unique hB hc hd (hcf.trans hdf.symm)]

theorem Augments.single {g : Functions} (hg : Differentiable ℂ g) (hz : g 0 = 0)
    (p : Polynomial ℂ) : Augments (fun z => p.eval z * exp (g z)) p := by
  classical
  refine ⟨Finsupp.single g p, ?_, funext (evaluate_single g p), ?_⟩
  · intro u hu
    have : u = g := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
    subst u
    exact ⟨hg, hz⟩
  · unfold coefficientSum
    apply Finsupp.sum_single_index
    rfl

theorem Augments.polynomial (p : Polynomial ℂ) : Augments (fun z => p.eval z) p := by
  simpa using Augments.single (g := 0) (differentiable_const _) rfl p

theorem Augments.add {f g : Functions} {p q : Polynomial ℂ}
    (hf : Augments f p) (hg : Augments g q) : Augments (f + g) (p + q) := by
  obtain ⟨c, hc, rfl, rfl⟩ := hf
  obtain ⟨d, hd, rfl, rfl⟩ := hg
  refine ⟨c + d, ?_, funext (evaluate_add c d), ?_⟩
  · intro u hu
    by_cases h : c u = 0
    · apply hd
      rw [Finsupp.mem_support_iff] at hu ⊢
      simpa [h] using hu
    · exact hc u (Finsupp.mem_support_iff.mpr h)
  · apply Finsupp.sum_add_index' <;> intros <;> rfl

theorem Augments.sum {ι : Type*} (s : Finset ι) {f : ι → Functions}
    {p : ι → Polynomial ℂ} (h : ∀ i ∈ s, Augments (f i) (p i)) :
    Augments (∑ i ∈ s, f i) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, eval_zero, Pi.zero_def] using Augments.polynomial 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Augments.mul {f g : Functions} {p q : Polynomial ℂ}
    (hf : Augments f p) (hg : Augments g q) : Augments (f * g) (p * q) := by
  obtain ⟨c, hc, rfl, rfl⟩ := hf
  obtain ⟨d, hd, rfl, rfl⟩ := hg
  have he (a : Coefficients) :
      evaluate a = ∑ u ∈ a.support, fun z => (a u).eval z * exp (u z) :=
    funext fun z => by simp only [evaluate, Finsupp.sum, Finset.sum_apply]
  rw [he c, he d]
  unfold coefficientSum Finsupp.sum
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Augments.sum
  intro u hu
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Augments.sum
  intro v hv
  have hz : (u + v) 0 = 0 := by simp [(hc u hu).2, (hd v hv).2]
  simpa only [eval_mul, Pi.add_apply, exp_add, Pi.mul_def, mul_mul_mul_comm] using
    Augments.single ((hc u hu).1.add (hd v hv).1) hz (c u * d v)

theorem Augments.scale {f : Functions} {p : Polynomial ℂ} (h : Augments f p) (a : ℂ) :
    Augments (a • f) (a • p) := by
  rw [Polynomial.smul_eq_C_mul]
  have hm := (Augments.polynomial (C a)).mul h
  convert hm using 1
  funext z
  simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, eval_C]

theorem Augments.exp {g : Functions} (hg : Differentiable ℂ g) :
    Augments (exp ∘ g) (C (exp (g 0))) := by
  let u := g - (fun _ => g 0)
  have hu : Differentiable ℂ u := hg.sub (differentiable_const _)
  have hz : u 0 = 0 := by simp [u]
  have he : (fun z => (C (Complex.exp (g 0))).eval z * Complex.exp (u z)) = Complex.exp ∘ g := by
    funext z
    simp only [eval_C, ← exp_add, u, Pi.sub_apply, Function.comp_apply]
    congr 1
    ring
  rw [← he]
  exact Augments.single hu hz _

#print axioms Augments.unique
#print axioms Augments.mul

end Incidence.MELFiltration
