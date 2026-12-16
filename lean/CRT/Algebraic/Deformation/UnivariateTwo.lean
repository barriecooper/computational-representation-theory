module

public import CRT.Algebraic.Deformation.FinalProductClosure

/-! # Exactness and closedness of the univariate two-product locus -/

@[expose] public section

namespace Incidence.ProductWitnessTangent.Univariate
open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
noncomputable section

variable {ι : Type}

def block (a b : ℂ) : Program 1 2 :=
  (Program.empty.push (inputForm 0 0) (inputForm 0 0)).push (registerForm 0)
    (a • inputForm 1 0 + b • registerForm 0)

def entry (f : Polynomials 1) (k : ℕ) := f.coeff (Finsupp.single 0 k)

theorem top (a b : ℂ) :
    (block a b).registers 0 = a • X 0 ^ 3 + b • X 0 ^ 4 := by
  have scaled (c : ℂ) (f : AffineForm 1 1) (v : Fin 1 → Polynomials 1) :
      (c • f).eval v = c • f.eval v := by
    simp [AffineForm.eval, smul_smul, Finset.smul_sum, Pi.smul_apply]
  simp [block,Program.registers,scaled,smul_eq_C_mul]
  ring

theorem low (a b : ℂ) (f : Polynomials 1) (deg : f.totalDegree ≤ 4)
    (c : entry f 3 = 0) (d : entry f 4 = 0) : f ∈ (block a b).span := by
  rw [f.as_sum]
  apply Submodule.sum_mem
  intro m hm
  have eq : m = Finsupp.single 0 (m 0) := by
    apply DFunLike.ext; intro i
    rw [Subsingleton.elim i 0,Finsupp.single_eq_same]
  generalize hk : m 0 = k at eq
  subst m
  have l := (le_totalDegree hm).trans deg
  simp at l
  rw [← C_mul_X_pow_eq_monomial,C_mul']
  apply Submodule.smul_mem
  obtain rfl|rfl|rfl|rfl|rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  · rw [pow_zero]; exact (block a b).one_mem
  · rw [pow_one]; exact (block a b).input_mem _
  · exact ((block a b).mem_span_iff _).mpr
      ⟨registerForm 1,by simp [block,Program.output,Program.registers,pow_two]⟩
  · exact (mem_support_iff.mp hm c).elim
  exact (mem_support_iff.mp hm d).elim

theorem synthesize (a b : ℂ) (f : Polynomials 1) (deg : f.totalDegree ≤ 4)
    (c : ℂ) (h : entry f 3 = c*a) (k : entry f 4 = c*b) :
    f ∈ (block a b).span := by
  let p := block a b
  have mem : p.registers 0 ∈ p.span :=
    (p.mem_span_iff _).mpr ⟨registerForm 0,by simp [Program.output]⟩
  have sub : f - c • p.registers 0 ∈ p.span := by
    apply low
    · have d : (f - c • p.registers 0) ∈ restrictTotalDegree (Fin 1) ℂ 4 :=
        Submodule.sub_mem _ ((mem_restrictTotalDegree ..).mpr deg)
          (Submodule.smul_mem _ c ((mem_restrictTotalDegree ..).mpr (p.register_degree_le 0)))
      exact (mem_restrictTotalDegree ..).mp d
    · have ne : Finsupp.single (0 : Fin 1) 4 ≠ Finsupp.single 0 3 :=
        mt (Finsupp.single_injective 0).eq_iff.mp (by decide)
      simpa [entry,p,top,coeff_X_pow,ne,sub_eq_zero] using h
    have ne : Finsupp.single (0 : Fin 1) 3 ≠ Finsupp.single 0 4 :=
      mt (Finsupp.single_injective 0).eq_iff.mp (by decide)
    simpa [entry,p,top,coeff_X_pow,ne,sub_eq_zero] using k
  simpa using p.span.add_mem sub (p.span.smul_mem c mem)

def rankOne (u : ι → Polynomials 1) :=
  ∀ i j, entry (u i) 3 * entry (u j) 4 = entry (u i) 4 * entry (u j) 3

theorem compile (u : ι → Polynomials 1) (deg : ∀ i, (u i).totalDegree ≤ 4)
    (h : rankOne u) : ∃ p : TupleProgram 1 2 ι, p.output = u := by
  have factor : ∃ a b : ℂ, ∀ i, u i ∈ (block a b).span := by
    by_cases hz : ∀ i, entry (u i) 3 = 0
    · exact ⟨0,1,fun i => synthesize 0 1 _ (deg i) (entry (u i) 4)
        (by simp [hz]) (by simp)⟩
    push Not at hz
    obtain ⟨j,hj⟩ := hz
    refine ⟨entry (u j) 3,entry (u j) 4,fun i => synthesize _ _ _ (deg i)
      (entry (u i) 3 / entry (u j) 3) (by field_simp) ?_⟩
    field_simp
    linear_combination -(h i j)
  obtain ⟨a,b,k⟩ := factor
  choose f hf using fun i => ((block a b).mem_span_iff _).mp (k i)
  exact ⟨⟨block a b,f⟩,funext hf⟩

def coefficients (u : ι → Polynomials 1) : ι → ℕ → ℂ := fun i => entry (u i)

def locus (ι : Type) : Set (ι → ℕ → ℂ) :=
  {z | ∃ p : TupleProgram 1 2 ι, z = coefficients p.output}

theorem border_iff (u : ι → Polynomials 1) :
    coefficients u ∈ closure (locus ι) ↔
      (∀ i, (u i).totalDegree ≤ 4) ∧ rankOne u := by
  constructor
  · intro h
    constructor
    · intro i
      unfold totalDegree
      apply Finset.sup_le
      intro m hm
      have eq : m = Finsupp.single 0 (m 0) := by
        apply DFunLike.ext; intro j
        rw [Subsingleton.elim j 0,Finsupp.single_eq_same]
      generalize hk : m 0 = k at eq
      subst m
      by_contra! lt
      simp at lt
      have closed : IsClosed {z : ι → ℕ → ℂ | z i k = 0} := isClosed_eq (by fun_prop) continuous_const
      have sub : locus ι ⊆ {z : ι → ℕ → ℂ | z i k = 0} := by
        rintro z ⟨p,rfl⟩
        exact high_power (n := 2) (0 : Fin 1) k lt _ (p.program.output_degree_le (p.readout i))
      exact mem_support_iff.mp hm (closure_minimal sub closed h)
    intro i j
    have closed : IsClosed {a : ι → ℕ → ℂ | a i 3 * a j 4 = a i 4 * a j 3} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine closure_minimal ?_ closed h
    rintro z ⟨p,rfl⟩
    let f := (lcoeff ℂ (Finsupp.single (0 : Fin 1) 3))
    let g := (lcoeff ℂ (Finsupp.single (0 : Fin 1) 4))
    change f (p.output i) * g (p.output j) = g (p.output i) * f (p.output j)
    have hf : High 1 f := high_power _ _ (by decide)
    have hg : High 1 g := high_power _ _ (by decide)
    simp only [TupleProgram.output,high_readout f hf,high_readout g hg]
    ring
  rintro ⟨deg,h⟩
  obtain ⟨p,rfl⟩ := compile u deg h
  exact subset_closure (show coefficients p.output ∈ locus ι from ⟨p,rfl⟩)

theorem exact_iff (u : ι → Polynomials 1) :
    (∃ p : TupleProgram 1 2 ι, p.output = u) ↔
      (∀ i, (u i).totalDegree ≤ 4) ∧ rankOne u := by
  constructor
  · rintro ⟨p,rfl⟩
    exact (border_iff _).mp (subset_closure (show coefficients p.output ∈ locus ι from ⟨p,rfl⟩))
  exact fun h => compile _ h.1 h.2

/-- Even the ambient space of all coefficient sequences introduces no
extra limits. The uniform degree cutoff reconstructs a polynomial. -/
theorem closed (ι : Type) : IsClosed (locus ι) := by
  apply isClosed_of_closure_subset
  intro z h
  let u : ι → Polynomials 1 := fun i => ∑ k ∈ Finset.range 5, z i k • X 0 ^ k
  have eq : coefficients u = z := by
    funext i k
    change (lcoeff ℂ (Finsupp.single (0 : Fin 1) k)) (u i) = z i k
    unfold u
    rw [map_sum]
    have single (j : ℕ) : Finsupp.single (0 : Fin 1) j = Finsupp.single 0 k ↔ j = k := (Finsupp.single_injective 0).eq_iff
    simp only [map_smul,lcoeff_apply,coeff_X_pow,single,
      smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_range]
    split
    · rfl
    rename_i hk
    have cut : IsClosed {a : ι → ℕ → ℂ | a i k = 0} := isClosed_eq (by fun_prop) continuous_const
    have sub : locus ι ⊆ {a : ι → ℕ → ℂ | a i k = 0} := by
      rintro a ⟨p,rfl⟩
      exact high_power (n := 2) (0 : Fin 1) k (by omega) _ (p.program.output_degree_le (p.readout i))
    exact (show z i k = 0 from closure_minimal sub cut h).symm
  rw [← eq] at h ⊢
  obtain ⟨p,e⟩ := (exact_iff _).mpr ((border_iff _).mp h)
  exact ⟨p,congrArg coefficients e.symm⟩

end
end Incidence.ProductWitnessTangent.Univariate
