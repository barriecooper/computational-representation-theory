module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

@[expose] public section

namespace Incidence

open Complex Polynomial
open scoped BigOperators

/-- The polynomial-coefficient independence theorem for normalized entire
exponents. This proposition is an explicit premise of the conditional results. -/
def PolynomialExponentialIndependence : Prop :=
  ∀ (m : ℕ) (p : Fin m → Polynomial ℂ) (g : Fin m → ℂ → ℂ),
    (∀ i, Differentiable ℂ (g i)) →
    Function.Injective g →
    (∀ i, g i 0 = 0) →
    (∀ z, ∑ i, (p i).eval z * Complex.exp (g i z) = 0) →
    ∀ i, p i = 0

namespace MELFiltration

abbrev Functions := ℂ → ℂ
abbrev Coefficients := Functions →₀ Polynomial ℂ

noncomputable def evaluate (c : Coefficients) (z : ℂ) : ℂ :=
  c.sum fun g p => p.eval z * exp (g z)

theorem evaluate_add (a b : Coefficients) (z : ℂ) :
    evaluate (a + b) z = evaluate a z + evaluate b z := by
  apply Finsupp.sum_add_index'
  · simp
  · intro g p q
    simp [add_mul]

theorem evaluate_sub (a b : Coefficients) (z : ℂ) :
    evaluate (a - b) z = evaluate a z - evaluate b z := by
  apply Finsupp.sum_sub_index
  simp [sub_mul]

@[simp] theorem evaluate_zero (z : ℂ) : evaluate 0 z = 0 := by simp [evaluate]

@[simp] theorem evaluate_single (g : Functions) (p : Polynomial ℂ) (z : ℂ) :
    evaluate (Finsupp.single g p) z = p.eval z * exp (g z) := by
  apply Finsupp.sum_single_index
  simp

def Admissible (W : Submodule ℂ Functions) (g : Functions) : Prop :=
  g ∈ W ∧ Differentiable ℂ g ∧ g 0 = 0

def HasRep (W : Submodule ℂ Functions) (d : ℕ) (f : Functions) : Prop :=
  ∃ c : Coefficients, (∀ g, c g ≠ 0 → Admissible W g) ∧
    (∀ g, (c g).natDegree ≤ d) ∧ evaluate c = f

theorem HasRep.mono {W U : Submodule ℂ Functions} {d e : ℕ} {f : Functions}
    (hf : HasRep W d f) (hW : W ≤ U) (hd : d ≤ e) : HasRep U e f := by
  obtain ⟨c, hc, hdeg, rfl⟩ := hf
  exact ⟨c, fun g hg => ⟨hW (hc g hg).1, (hc g hg).2⟩, fun g => (hdeg g).trans hd, rfl⟩

theorem HasRep.zero (W : Submodule ℂ Functions) (d : ℕ) : HasRep W d 0 := by
  exact ⟨0, by simp, by simp, funext evaluate_zero⟩

theorem HasRep.add {W : Submodule ℂ Functions} {d : ℕ} {f g : Functions}
    (hf : HasRep W d f) (hg : HasRep W d g) : HasRep W d (f + g) := by
  obtain ⟨a, ha, had, rfl⟩ := hf
  obtain ⟨b, hb, hbd, rfl⟩ := hg
  refine ⟨a + b, fun u hu => ?_, fun u => ?_, funext (evaluate_add a b)⟩
  · by_cases h : a u = 0
    · exact hb u (by simpa [h] using hu)
    · exact ha u h
  · exact (Polynomial.natDegree_add_le _ _).trans (max_le (had u) (hbd u))

theorem HasRep.single {W : Submodule ℂ Functions} {d : ℕ} {g : Functions}
    (hg : Admissible W g) (p : Polynomial ℂ) (hp : p.natDegree ≤ d) :
    HasRep W d (fun z => p.eval z * exp (g z)) := by
  classical
  refine ⟨Finsupp.single g p, fun u hu => ?_, fun u => ?_, funext (evaluate_single g p)⟩
  · by_cases he : g = u
    · exact he ▸ hg
    · simp [he] at hu
  · by_cases he : g = u <;> simp [he, hp]

theorem HasRep.polynomial (W : Submodule ℂ Functions) {d : ℕ} (p : Polynomial ℂ) (hp : p.natDegree ≤ d) :
    HasRep W d (fun z => p.eval z) := by
  simpa using HasRep.single (g := 0) (W := W) ⟨W.zero_mem, differentiable_const _, rfl⟩ p hp

theorem HasRep.sum {ι : Type*} (S : Finset ι) {W : Submodule ℂ Functions} {d : ℕ}
    (f : ι → Functions) (h : ∀ i ∈ S, HasRep W d (f i)) : HasRep W d (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using HasRep.zero W d
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem HasRep.decompose {W : Submodule ℂ Functions} {d : ℕ} {f : Functions}
    (hf : HasRep W d f) :
    ∃ c : Coefficients, (∀ g ∈ c.support, Admissible W g) ∧
      (∀ g ∈ c.support, (c g).natDegree ≤ d) ∧
      f = ∑ g ∈ c.support, fun z => (c g).eval z * exp (g z) := by
  obtain ⟨c, hc, hd, rfl⟩ := hf
  exact ⟨c, fun g hg => hc _ (Finsupp.mem_support_iff.mp hg), fun g _ => hd g,
    funext fun z => by simp only [evaluate, Finsupp.sum, Finset.sum_apply]⟩

theorem HasRep.scale {W : Submodule ℂ Functions} {d : ℕ} {f : Functions}
    (hf : HasRep W d f) (a : ℂ) : HasRep W d (a • f) := by
  obtain ⟨c, hc, hd, rfl⟩ := hf.decompose
  rw [Finset.smul_sum]
  apply HasRep.sum
  intro g hg
  have hd' : (C a * c g).natDegree ≤ d := Polynomial.natDegree_mul_le.trans (by simpa using hd g hg)
  have h := HasRep.single (hc g hg) (C a * c g) hd'
  change HasRep W d (fun z => a * ((c g).eval z * exp (g z)))
  simpa [mul_assoc] using h

theorem HasRep.mul {W : Submodule ℂ Functions} {d e : ℕ} {f g : Functions}
    (hf : HasRep W d f) (hg : HasRep W e g) : HasRep W (d + e) (f * g) := by
  obtain ⟨a, ha, had, rfl⟩ := hf.decompose
  obtain ⟨b, hb, hbd, rfl⟩ := hg.decompose
  rw [Finset.sum_mul]
  apply HasRep.sum
  intro u hu
  rw [Finset.mul_sum]
  apply HasRep.sum
  intro v hv
  have he : Admissible W (u + v) :=
    ⟨W.add_mem (ha u hu).1 (hb v hv).1, (ha u hu).2.1.add (hb v hv).2.1,
      by simp [(ha u hu).2.2, (hb v hv).2.2]⟩
  have hr := HasRep.single he (a u * b v)
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (had u hu) (hbd v hv)))
  simpa only [Polynomial.eval_mul, Pi.add_apply, exp_add, Pi.mul_def,
    mul_mul_mul_comm] using hr

private theorem constant_mem {W : Submodule ℂ Functions}
    (h1 : (fun _ => (1 : ℂ)) ∈ W) (a : ℂ) : (fun _ => a) ∈ W := by
  have he : (a • (fun _ : ℂ => (1 : ℂ))) = fun _ => a := by
    funext z
    change a * 1 = a
    simp
  simpa only [he] using W.smul_mem a h1

theorem HasRep.exp {W : Submodule ℂ Functions} {d : ℕ} {g : Functions}
    (h1 : (fun _ => (1 : ℂ)) ∈ W) (hg : g ∈ W) (he : Differentiable ℂ g) :
    HasRep W d (exp ∘ g) := by
  let u := g - (fun _ => g 0)
  have hu : Admissible W u := by
    refine ⟨W.sub_mem hg ?_, he.sub (differentiable_const _), by simp [u]⟩
    exact constant_mem h1 _
  have hr := HasRep.single hu (C (Complex.exp (g 0))) (by simp : (C (Complex.exp (g 0))).natDegree ≤ d)
  have eq : (fun z => (C (Complex.exp (g 0))).eval z * Complex.exp (u z)) = Complex.exp ∘ g := by
    funext z
    simp only [eval_C, ← exp_add, u, Pi.sub_apply, Function.comp_apply]
    congr 1
    ring
  rwa [eq] at hr

private theorem evaluate_eq_zero (hB : PolynomialExponentialIndependence)
    (c : Coefficients) (hc : ∀ g ∈ c.support, Differentiable ℂ g ∧ g 0 = 0)
    (he : evaluate c = 0) : c = 0 := by
  classical
  let i := Fintype.card ↥c.support
  let e : Fin i ≃ ↥c.support := (Fintype.equivFin _).symm
  let g (j : Fin i) : Functions := e j
  have hsum (z : ℂ) : ∑ j, (c (g j)).eval z * exp (g j z) = 0 := by
    have hz : evaluate c z = 0 := congrFun he z
    change ∑ j, (c (↑(e j))).eval z * exp ((e j).val z) = 0
    rw [Equiv.sum_comp e (fun u : ↥c.support => (c u.val).eval z * exp (u.val z))]
    rw [show (Finset.univ : Finset ↥c.support) = c.support.attach by ext; simp,
      Finset.sum_attach c.support (fun u : Functions => (c u).eval z * exp (u z))]
    exact hz
  have all := hB i (c ∘ g) g (fun j => (hc _ (e j).property).1)
    (fun a b hab => e.injective (Subtype.ext hab)) (fun j => (hc _ (e j).property).2) hsum
  apply Finsupp.ext
  intro u
  by_cases hu : u ∈ c.support
  · have h := all (e.symm ⟨u, hu⟩)
    simpa [g] using h
  · simpa using Finsupp.notMem_support_iff.mp hu

theorem evaluate_unique (hB : PolynomialExponentialIndependence) {a b : Coefficients}
    (ha : ∀ g ∈ a.support, Differentiable ℂ g ∧ g 0 = 0)
    (hb : ∀ g ∈ b.support, Differentiable ℂ g ∧ g 0 = 0)
    (he : evaluate a = evaluate b) : a = b := by
  apply sub_eq_zero.mp (evaluate_eq_zero hB (a - b) ?_ ?_)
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

theorem polynomial_degree (hB : PolynomialExponentialIndependence)
    {W : Submodule ℂ Functions} {d : ℕ} {p : Polynomial ℂ}
    (h : HasRep W d (fun z => p.eval z)) : p.natDegree ≤ d := by
  classical
  obtain ⟨c, hc, hd, he⟩ := h
  have he' : evaluate c = evaluate (Finsupp.single 0 p) := by
    funext z
    simp [he]
  have eq := evaluate_unique hB (fun g hg => (hc g (Finsupp.mem_support_iff.mp hg)).2)
    (b := Finsupp.single 0 p) (fun g hg => by
      have hzero := Finsupp.support_single_subset hg
      have : g = 0 := Finset.mem_singleton.mp hzero
      subst g
      exact ⟨differentiable_const _, rfl⟩) he'
  simpa [eq] using hd 0

theorem log_mem (hB : PolynomialExponentialIndependence) {W : Submodule ℂ Functions}
    (h1 : (fun _ => (1 : ℂ)) ∈ W) {d : ℕ} {g : Functions}
    (hg : Differentiable ℂ g) (h : HasRep W d (exp ∘ g)) : g ∈ W := by
  classical
  obtain ⟨c, hc, _, he⟩ := h
  let u := g - (fun _ => g 0)
  let p := C (exp (g 0))
  have he' : evaluate c = evaluate (Finsupp.single u p) := by
    funext z
    simp only [he, evaluate_single, p, eval_C, ← exp_add, u, Pi.sub_apply, Function.comp_apply]
    congr 1
    ring
  have eq := evaluate_unique hB (fun w hw => (hc w (Finsupp.mem_support_iff.mp hw)).2)
    (b := Finsupp.single u p) (fun w hw => by
      have : w = u := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
      subst w
      exact ⟨hg.sub (differentiable_const _), by simp [u]⟩) he'
  have hp : c u ≠ 0 := by simp [eq, p, exp_ne_zero]
  have hconst : (fun _ => g 0) ∈ W := by
    exact constant_mem h1 _
  have hsum := W.add_mem (hc u hp).1 hconst
  convert hsum using 1
  funext z
  simp [u]

#print axioms polynomial_degree
#print axioms log_mem

end MELFiltration
end Incidence
