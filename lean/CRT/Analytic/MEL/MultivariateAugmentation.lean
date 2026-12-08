module

public import CRT.Analytic.MEL.MultivariateIndependence

@[expose] public section

namespace Incidence.MELMultivariateFiltration

open Complex
open scoped BigOperators

abbrev Functions (r : ℕ) := MELCoordinates r → ℂ
abbrev Polynomials (r : ℕ) := MvPolynomial (Fin r) ℂ
abbrev Coefficients (r : ℕ) := Functions r →₀ Polynomials r

variable {r : ℕ}

noncomputable def evaluate (c : Coefficients r) (z : MELCoordinates r) : ℂ :=
  c.sum fun g p => MvPolynomial.eval z p * exp (g z)

theorem evaluate_add (a b : Coefficients r) (z : MELCoordinates r) :
    evaluate (a + b) z = evaluate a z + evaluate b z := by
  apply Finsupp.sum_add_index'
  · simp
  · intro g p q
    simp [add_mul]

theorem evaluate_sub (a b : Coefficients r) (z : MELCoordinates r) :
    evaluate (a - b) z = evaluate a z - evaluate b z := by
  apply Finsupp.sum_sub_index
  simp [sub_mul]

@[simp] theorem evaluate_zero (z : MELCoordinates r) : evaluate 0 z = 0 := by simp [evaluate]

@[simp] theorem evaluate_single (g : Functions r) (p : Polynomials r) (z : MELCoordinates r) :
    evaluate (Finsupp.single g p) z = MvPolynomial.eval z p * exp (g z) := by
  apply Finsupp.sum_single_index
  simp

def Admissible (W : Submodule ℂ (Functions r)) (g : Functions r) : Prop :=
  g ∈ W ∧ Differentiable ℂ g ∧ g 0 = 0

private theorem evaluate_eq_zero (hB : MultivariatePolynomialExponentialIndependence r)
    (c : Coefficients r) (hc : ∀ g ∈ c.support, Differentiable ℂ g ∧ g 0 = 0)
    (he : evaluate c = 0) : c = 0 := by
  classical
  let i := Fintype.card ↥c.support
  let e : Fin i ≃ ↥c.support := (Fintype.equivFin _).symm
  let g (j : Fin i) : Functions r := e j
  have hsum (z : MELCoordinates r) : ∑ j, MvPolynomial.eval z (c (g j)) * exp (g j z) = 0 := by
    have hz : evaluate c z = 0 := congrFun he z
    change ∑ j, MvPolynomial.eval z (c (↑(e j))) * exp ((e j).val z) = 0
    rw [Equiv.sum_comp e (fun u : ↥c.support => MvPolynomial.eval z (c u.val) * exp (u.val z))]
    rw [show (Finset.univ : Finset ↥c.support) = c.support.attach by ext; simp,
      Finset.sum_attach c.support (fun u : Functions r => MvPolynomial.eval z (c u) * exp (u z))]
    exact hz
  have all := hB i (c ∘ g) g (fun j => (hc _ (e j).property).1)
    (fun a b hab => e.injective (Subtype.ext hab)) (fun j => (hc _ (e j).property).2) hsum
  apply Finsupp.ext
  intro u
  by_cases hu : u ∈ c.support
  · have h := all (e.symm ⟨u, hu⟩)
    simpa [g] using h
  · simpa using Finsupp.notMem_support_iff.mp hu

theorem evaluate_unique (hB : PolynomialExponentialIndependence) {a b : Coefficients r}
    (ha : ∀ g ∈ a.support, Differentiable ℂ g ∧ g 0 = 0)
    (hb : ∀ g ∈ b.support, Differentiable ℂ g ∧ g 0 = 0)
    (he : evaluate a = evaluate b) : a = b := by
  apply sub_eq_zero.mp
    (evaluate_eq_zero (MELMultivariate.independence_of_univariate hB r) (a - b) ?_ ?_)
  · intro g hg
    by_cases h : a g = 0
    · apply hb
      rw [Finsupp.mem_support_iff] at hg ⊢
      intro hn
      exact hg (by simp [h, hn])
    · exact ha _ (Finsupp.mem_support_iff.mpr h)
  · funext z
    rw [evaluate_sub, he, sub_self]
    rfl

noncomputable def coefficientSum (c : Coefficients r) : Polynomials r :=
  c.sum fun _ p => p

/-- A finite normalized representation with exponents in W and the indicated
sum of polynomial coefficients. -/
def Represents (W : Submodule ℂ (Functions r)) (f : Functions r) (p : Polynomials r) : Prop :=
  ∃ c : Coefficients r, (∀ g ∈ c.support, Admissible W g) ∧
    evaluate c = f ∧ coefficientSum c = p

namespace Represents

open MvPolynomial

theorem mono {W U : Submodule ℂ (Functions r)} {f : Functions r} {p : Polynomials r}
    (hf : Represents W f p) (h : W ≤ U) : Represents U f p := by
  obtain ⟨c, hc, he, hp⟩ := hf
  exact ⟨c, fun g hg => ⟨h (hc g hg).1, (hc g hg).2⟩, he, hp⟩

theorem unique (hB : PolynomialExponentialIndependence)
    {W U : Submodule ℂ (Functions r)} {f : Functions r} {p q : Polynomials r}
    (hp : Represents W f p) (hq : Represents U f q) : p = q := by
  obtain ⟨c, hc, he, rfl⟩ := hp
  obtain ⟨d, hd, hf, rfl⟩ := hq
  rw [evaluate_unique hB
    (fun g hg => (hc g hg).2) (fun g hg => (hd g hg).2) (he.trans hf.symm)]

theorem single {W : Submodule ℂ (Functions r)} {g : Functions r} (hg : Admissible W g)
    (p : Polynomials r) : Represents W (fun z => eval z p * exp (g z)) p := by
  classical
  refine ⟨Finsupp.single g p, ?_, funext (evaluate_single g p), ?_⟩
  · intro u hu
    have : u = g := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
    subst u
    exact hg
  · unfold coefficientSum
    apply Finsupp.sum_single_index
    rfl

theorem polynomial (W : Submodule ℂ (Functions r)) (p : Polynomials r) :
    Represents W (fun z => eval z p) p := by
  simpa using single (g := 0) ⟨W.zero_mem, differentiable_const _, rfl⟩ p

theorem zero (W : Submodule ℂ (Functions r)) : Represents W 0 0 := by
  simpa only [map_zero, Pi.zero_def] using polynomial W 0

theorem add {W : Submodule ℂ (Functions r)} {f g : Functions r} {p q : Polynomials r}
    (hf : Represents W f p) (hg : Represents W g q) : Represents W (f + g) (p + q) := by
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

theorem sum {ι : Type*} (s : Finset ι) {W : Submodule ℂ (Functions r)}
    {f : ι → Functions r} {p : ι → Polynomials r} (h : ∀ i ∈ s, Represents W (f i) (p i)) :
    Represents W (∑ i ∈ s, f i) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero W
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mul {W : Submodule ℂ (Functions r)} {f g : Functions r} {p q : Polynomials r}
    (hf : Represents W f p) (hg : Represents W g q) : Represents W (f * g) (p * q) := by
  obtain ⟨c, hc, rfl, rfl⟩ := hf
  obtain ⟨d, hd, rfl, rfl⟩ := hg
  have he (a : Coefficients r) :
      evaluate a = ∑ u ∈ a.support, fun z => eval z (a u) * exp (u z) :=
    funext fun z => by simp only [evaluate, Finsupp.sum, Finset.sum_apply]
  rw [he c, he d]
  unfold coefficientSum Finsupp.sum
  rw [Finset.sum_mul, Finset.sum_mul]
  apply sum
  intro u hu
  rw [Finset.mul_sum, Finset.mul_sum]
  apply sum
  intro v hv
  have hadm : Admissible W (u + v) :=
    ⟨W.add_mem (hc u hu).1 (hd v hv).1, (hc u hu).2.1.add (hd v hv).2.1,
      by simp [(hc u hu).2.2, (hd v hv).2.2]⟩
  simpa only [map_mul, Pi.add_apply, exp_add, Pi.mul_def, mul_mul_mul_comm] using
    single hadm (c u * d v)

theorem scale {W : Submodule ℂ (Functions r)} {f : Functions r} {p : Polynomials r}
    (h : Represents W f p) (a : ℂ) : Represents W (a • f) (a • p) := by
  rw [MvPolynomial.smul_eq_C_mul]
  have hm := (polynomial W (C a)).mul h
  convert hm using 1
  funext z
  simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, eval_C]

private theorem constant_mem {W : Submodule ℂ (Functions r)}
    (h1 : (fun _ => (1 : ℂ)) ∈ W) (a : ℂ) : (fun _ => a) ∈ W := by
  simpa [Pi.smul_def] using W.smul_mem a h1

private theorem normalized_eval (g : Functions r) (z : MELCoordinates r) :
    eval z (C (Complex.exp (g 0))) * Complex.exp (g z - g 0) =
      Complex.exp (g z) := by
  simp only [eval_C, ← exp_add]
  congr 1
  ring

theorem exp {W : Submodule ℂ (Functions r)} {g : Functions r}
    (h1 : (fun _ => (1 : ℂ)) ∈ W) (hg : g ∈ W) (hd : Differentiable ℂ g) :
    Represents W (Complex.exp ∘ g) (C (Complex.exp (g 0))) := by
  have hu : Admissible W (g - (fun _ => g 0)) :=
    ⟨W.sub_mem hg (constant_mem h1 _), hd.sub (differentiable_const _), by simp⟩
  change Represents W (fun z => Complex.exp (g z)) (C (Complex.exp (g 0)))
  simpa only [Pi.sub_apply, normalized_eval] using single hu (C (Complex.exp (g 0)))

theorem log_mem (hB : PolynomialExponentialIndependence) {W : Submodule ℂ (Functions r)}
    (h1 : (fun _ => (1 : ℂ)) ∈ W) {g : Functions r} {q : Polynomials r}
    (hg : Differentiable ℂ g) (h : Represents W (Complex.exp ∘ g) q) : g ∈ W := by
  classical
  obtain ⟨c, hc, he, _⟩ := h
  let u := g - (fun _ => g 0)
  let p : Polynomials r := C (Complex.exp (g 0))
  have he' : evaluate c = evaluate (Finsupp.single u p) := by
    funext z
    simpa only [evaluate_single, p, u, Pi.sub_apply, normalized_eval, Function.comp_apply] using congrFun he z
  have eq := evaluate_unique hB
    (fun w hw => (hc w hw).2) (b := Finsupp.single u p) (fun w hw => by
      have : w = u := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
      subst w
      exact ⟨hg.sub (differentiable_const _), by simp [u]⟩) he'
  have hp : u ∈ c.support := by
    rw [Finsupp.mem_support_iff, eq]
    simp [p, exp_ne_zero]
  have hsum := W.add_mem (hc u hp).1 (constant_mem h1 (g 0))
  convert hsum using 1
  funext z
  simp [u]

#print axioms unique
#print axioms log_mem

end Represents
end Incidence.MELMultivariateFiltration
