module

public import CRT.Algebraic.Geometry.WeightedChartLiftCost
public import CRT.Algebraic.Geometry.ProjectiveQuotients

@[expose] public section

namespace Incidence.GradedChartSupport

open MvPolynomial Set
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open FilteredProductSpans WeightedChart
open scoped BigOperators

abbrev Index (n D : ℕ) := Σ j : Fin (D + 1), Fin (n * j.val + 1)

def size (n D : ℕ) : ℕ := ∑ j ∈ Finset.range (D + 1), (n * j + 1)

private theorem card_index (n D : ℕ) : Fintype.card (Index n D) = size n D := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, size]
  exact Fin.sum_univ_eq_sum_range (fun j => n * j + 1) (D + 1)

private theorem size_succ (n D : ℕ) : size n (D + 1) = size n D + (n * (D + 1) + 1) := by
  exact Finset.sum_range_succ _ _

private theorem size_pos (n D : ℕ) : 0 < size n D := by
  induction D with
  | zero => simp [size]
  | succ D ih => rw [size_succ]; omega

private theorem size_ge_two (n D : ℕ) : 2 ≤ size n (D + 1) := by
  rw [size_succ]
  have h := size_pos n D
  omega

noncomputable def exponent (j i : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 j + Finsupp.single 1 i

private theorem exponent_zero (j i : ℕ) : exponent j i 0 = j := by simp [exponent]
private theorem exponent_one (j i : ℕ) : exponent j i 1 = i := by simp [exponent]

private theorem exponent_degree (j i : ℕ) : (exponent j i).degree = j + i := by
  rw [exponent, map_add, Finsupp.degree_single, Finsupp.degree_single]

private theorem monomial_eq_powers (j i : ℕ) :
    monomial (exponent j i) (1 : ℂ) = X 0 ^ j * X 1 ^ i := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, exponent]

noncomputable def chartMonomial (n D : ℕ) (a : Index n D) : Polynomials 2 :=
  monomial (exponent a.1.val a.2.val) 1

noncomputable def chartSpan (n D : ℕ) : Submodule ℂ (Polynomials 2) :=
  Submodule.span ℂ (range (chartMonomial n D))

private theorem pair_exponents_injective {n D : ℕ} :
    Function.Injective (fun a : Index n D => exponent a.1.val a.2.val) := by
  rintro ⟨j, i⟩ ⟨k, l⟩ h
  have hj : j = k := Fin.ext (by simpa only [exponent_zero] using congrArg (fun e => e 0) h)
  subst k
  have hi : i = l := Fin.ext (by simpa only [exponent_one] using congrArg (fun e => e 1) h)
  subst l
  rfl

theorem chart_basis_independent (n D : ℕ) : LinearIndependent ℂ (chartMonomial n D) := by
  change LinearIndependent ℂ (fun a : Index n D => monomial (exponent a.1.val a.2.val) 1)
  simpa only [Function.comp_def, coe_basisMonomials] using
    (basisMonomials (Fin 2) ℂ).linearIndependent.comp _ pair_exponents_injective

theorem chartSpan_finrank (n D : ℕ) : Module.finrank ℂ (chartSpan n D) = size n D :=
  (finrank_span_eq_card (chart_basis_independent n D)).trans (card_index n D)

private noncomputable def withDirectionExponent (n D : ℕ) : Option (Index n D) → Fin 2 →₀ ℕ
  | none => exponent 0 1
  | some a => exponent a.1.val a.2.val

private theorem direction_exponent_distinct {n D : ℕ} (a : Index n D) :
    exponent 0 1 ≠ exponent a.1.val a.2.val := by
  intro h
  have hz : a.1.val = 0 := by simpa only [exponent_zero] using (congrArg (fun e => e 0) h).symm
  have ho : a.2.val = 1 := by simpa only [exponent_one] using (congrArg (fun e => e 1) h).symm
  have hlt := a.2.isLt
  simp [hz, ho] at hlt

private theorem withDirectionExponent_injective (n D : ℕ) :
    Function.Injective (withDirectionExponent n D) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact (direction_exponent_distinct b h).elim
  | some a =>
    cases b with
    | none => exact (direction_exponent_distinct a h.symm).elim
    | some b => exact congrArg some (pair_exponents_injective h)

theorem chartSpan_lower {n D b : ℕ} (h : Attainable 2 b (chartSpan n D)) : size n D - 2 ≤ b := by
  obtain ⟨t, ht, p, hp⟩ := h
  let F : Option (Index n D) → Polynomials 2 := fun a => monomial (withDirectionExponent n D a) 1
  have hmem (a : Option (Index n D)) : F a ∈ p.span := by
    cases a with
    | none => simpa [F, withDirectionExponent, monomial_eq_powers] using p.input_mem 1
    | some i =>
      change chartMonomial n D i ∈ p.span
      exact hp (Submodule.subset_span (mem_range_self i))
  have hi : LinearIndependent ℂ F := by
    simpa only [F, Function.comp_def, coe_basisMonomials] using
      (basisMonomials (Fin 2) ℂ).linearIndependent.comp _ (withDirectionExponent_injective n D)
  let _ : Module.Finite ℂ p.span := attainable_finite ⟨t, le_rfl, p, le_rfl⟩
  let lift (a : Option (Index n D)) : p.span := ⟨F a, hmem a⟩
  have hi' : LinearIndependent ℂ lift := hi.of_comp p.span.subtype
  have hcard := hi'.fintype_card_le_finrank
  rw [Fintype.card_option, card_index] at hcard
  have hdim := attainable_finrank (show Attainable 2 t p.span from ⟨t, le_rfl, p, le_rfl⟩)
  omega

private theorem support_row (p : Program 2 t) (j : ℕ) (hj : X 0 ^ j ∈ p.span) (d : ℕ) :
    ∃ q : Program 2 (t + d), p.span ≤ q.span ∧ ∀ i ≤ d, X 0 ^ j * X 1 ^ i ∈ q.span := by
  induction d with
  | zero => exact ⟨p, le_rfl, fun i hi => by simpa [Nat.eq_zero_of_le_zero hi] using hj⟩
  | succ d ih =>
    obtain ⟨q, hq, hm⟩ := ih
    obtain ⟨f, hf⟩ := (q.mem_span_iff _).mp (hm d le_rfl)
    obtain ⟨g, hg⟩ := (q.mem_span_iff _).mp (q.input_mem 1)
    refine ⟨q.push f g, hq.trans (q.span_push f g), fun i hi => ?_⟩
    by_cases hid : i ≤ d
    · exact q.span_push f g (hm i hid)
    · obtain rfl : i = d + 1 := by omega
      rw [pow_succ, ← mul_assoc, ← hf, ← hg]
      exact q.product_mem f g

private theorem support_block (n D : ℕ) :
    ∃ p : Program 2 (size n D - 2), ∀ j ≤ D, ∀ i ≤ n * j, X 0 ^ j * X 1 ^ i ∈ p.span := by
  induction D with
  | zero =>
    have h : size n 0 - 2 = 0 := by simp [size]
    rw [h]
    refine ⟨Program.empty, fun j hj i hi => ?_⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    obtain rfl : i = 0 := by simpa using hi
    simpa using (Program.empty : Program 2 0).one_mem
  | succ D ih =>
    by_cases hD : D = 0
    · subst D
      have h : size n 1 - 2 = n := by simp [size, Finset.sum_range_succ]; omega
      rw [h]
      have hrow := support_row (Program.empty : Program 2 0) 1
        (by simpa using (Program.empty : Program 2 0).input_mem 0) n
      rw [Nat.zero_add] at hrow
      obtain ⟨p, _, hp⟩ := hrow
      refine ⟨p, fun j hj i hi => ?_⟩
      rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
      · obtain rfl : i = 0 := by simpa using hi
        simpa using p.one_mem
      · exact hp i (by simpa using hi)
    · obtain ⟨p, hp⟩ := ih
      obtain ⟨f, hf⟩ := (p.mem_span_iff (X 0 ^ D)).mp (by simpa using hp D le_rfl 0 (Nat.zero_le _))
      obtain ⟨g, hg⟩ := (p.mem_span_iff _).mp (p.input_mem 0)
      have hnew : X 0 ^ (D + 1) ∈ (p.push f g).span := by
        rw [pow_succ, ← hf, ← hg]
        exact p.product_mem f g
      obtain ⟨q, hq, hrow⟩ := support_row (p.push f g) (D + 1) hnew (n * (D + 1))
      have hbudget : size n D - 2 + 1 + n * (D + 1) = size n (D + 1) - 2 := by
        have hb : 2 ≤ size n D := by cases D with
          | zero => exact (hD rfl).elim
          | succ D => exact size_ge_two n D
        rw [size_succ]
        omega
      have hw : ∃ v : Program 2 (size n D - 2 + 1 + n * (D + 1)),
          ∀ j ≤ D + 1, ∀ i ≤ n * j, X 0 ^ j * X 1 ^ i ∈ v.span := by
        refine ⟨q, fun j hj i hi => ?_⟩
        by_cases hle : j ≤ D
        · exact hq (p.span_push f g (hp j hle i hi))
        · obtain rfl : j = D + 1 := by omega
          exact hrow i hi
      rwa [hbudget] at hw

/-- The additional direction input is always available to a supporting
program, even though it lies outside this graded chart span. -/
theorem chartSpan_exact (n D b : ℕ) :
    Attainable 2 b (chartSpan n D) ↔ size n D - 2 ≤ b := by
  refine ⟨chartSpan_lower, fun h => ?_⟩
  obtain ⟨p, hp⟩ := support_block n D
  refine ⟨_, h, p, Submodule.span_le.mpr ?_⟩
  rintro _ ⟨⟨j, i⟩, rfl⟩
  rw [chartMonomial, monomial_eq_powers]
  exact hp _ (Nat.le_of_lt_succ j.isLt) _ (Nat.le_of_lt_succ i.isLt)

theorem size_formula (n D : ℕ) : size n D = D + 1 + n * ((D + 1) * D / 2) := by
  unfold size
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_id]
  simp [Nat.add_comm]

private abbrev PositiveIndex (n D : ℕ) := Σ j : Fin D, Fin (n * (j.val + 1) + 1)

private theorem card_positive (n D : ℕ) : Fintype.card (PositiveIndex n D) = size n D - 1 := by
  have he : size n D = 1 + Fintype.card (PositiveIndex n D) := by
    rw [← card_index, Fintype.card_sigma, Fintype.card_sigma, Fin.sum_univ_succ]
    simp
  omega

private noncomputable def discardThrough (d : ℕ) : Polynomials 2 →ₗ[ℂ] Polynomials 2 :=
  LinearMap.id - ∑ j ∈ Finset.range (d + 1), homogeneousComponent j

private theorem discardThrough_apply (d : ℕ) (f : Polynomials 2) :
    discardThrough d f = f - ∑ j ∈ Finset.range (d + 1), homogeneousComponent j f := by
  simp [discardThrough, LinearMap.sum_apply]

private theorem discardThrough_low {d : ℕ} {f : Polynomials 2} (h : f.totalDegree ≤ d) :
    discardThrough d f = 0 := by
  rw [discardThrough_apply, sum_components_eq h, sub_self]

private theorem discardThrough_high {d l : ℕ} {f : Polynomials 2}
    (hd : d < l) (hf : f.IsHomogeneous l) : discardThrough d f = f := by
  rw [discardThrough_apply]
  have hsum : ∑ j ∈ Finset.range (d + 1), homogeneousComponent j f = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : j < l := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans_lt hd
    rw [homogeneousComponent_of_mem hf, ite_eq_right hj'.ne]
  rw [hsum, sub_zero]

private theorem transverse_monomial (p j i : ℕ) :
    transverse p (monomial (exponent j i) 1) = monomial (exponent (p * j) i) 1 := by
  simp only [monomial_eq_powers, map_mul, map_pow, transverse, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_mul]

/-- The exponent p of the transverse lift is independent of the chart
weight n. The image contains all N−1 nonconstant coefficient directions. -/
theorem lifted_chartSpan_lower (n D m b : ℕ) (hD : 0 < D) (hm : 0 < m)
    (h : Attainable 2 b ((chartSpan n D).map (transverse (2 ^ m)).toLinearMap)) :
    size n D - 2 + m ≤ b := by
  let F (a : PositiveIndex n D) : Polynomials 2 :=
    monomial (exponent (2 ^ m * (a.1.val + 1)) a.2.val) 1
  let W := (chartSpan n D).map (transverse (2 ^ m)).toLinearMap
  let L := discardThrough (2 ^ (m - 1))
  have hF (a : PositiveIndex n D) : F a ∈ W := by
    let i : Index n D := ⟨a.1.succ, a.2⟩
    have hi : chartMonomial n D i ∈ chartSpan n D :=
      Submodule.subset_span (mem_range_self i)
    have hh := Submodule.mem_map_of_mem (f := (transverse (2 ^ m)).toLinearMap) hi
    change transverse (2 ^ m) (monomial (exponent (a.1.val + 1) a.2.val) 1) ∈ W at hh
    rwa [transverse_monomial] at hh
  have hp : 0 < (2 : ℕ) ^ m := by positivity
  have hinj : Function.Injective (fun a : PositiveIndex n D =>
      exponent (2 ^ m * (a.1.val + 1)) a.2.val) := by
    rintro ⟨j, i⟩ ⟨k, l⟩ h
    have hj : j = k := by
      apply Fin.ext
      have he : 2 ^ m * (j.val + 1) = 2 ^ m * (k.val + 1) := by
        simpa only [exponent_zero] using congrArg (fun e => e 0) h
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hp he)
    subst k
    have hi : i = l := Fin.ext (by simpa only [exponent_one] using congrArg (fun e => e 1) h)
    subst l
    rfl
  have hi : LinearIndependent ℂ F := by
    simpa only [F, Function.comp_def, coe_basisMonomials] using
      (basisMonomials (Fin 2) ℂ).linearIndependent.comp _ hinj
  have hmem (a : PositiveIndex n D) : F a ∈ W.map L := by
    have hf : (F a).IsHomogeneous (2 ^ m * (a.1.val + 1) + a.2.val) :=
      isHomogeneous_monomial _ (exponent_degree _ _)
    have hb : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
    have hle : 2 ^ m ≤ 2 ^ m * (a.1.val + 1) + a.2.val := by
      rw [Nat.mul_add, mul_one]; omega
    exact Submodule.mem_map.mpr ⟨F a, hF a, discardThrough_high (hb.trans_le hle) hf⟩
  have hdim : Module.finrank ℂ (W.map L) ≤ b - (m - 1) :=
    attainable_projected_finrank h L (m - 1) (fun _ => discardThrough_low)
  have hfinite : Attainable 2 b W := h
  let _ := attainable_finite hfinite
  let _ : Module.Finite ℂ (W.map L) := Module.Finite.of_surjective
    (L.domRestrict W |>.codRestrict (W.map L) (fun v => Submodule.mem_map_of_mem v.property))
    (fun ⟨_, hz⟩ => by
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hz
      exact ⟨⟨v, hv⟩, rfl⟩)
  let lift (i : PositiveIndex n D) : W.map L := ⟨F i, hmem i⟩
  have hli : LinearIndependent ℂ lift := hi.of_comp (W.map L).subtype
  have hc := hli.fintype_card_le_finrank.trans hdim
  rw [card_positive] at hc
  have hs : 2 ≤ size n D := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
    exact size_ge_two n d
  omega

private theorem transverse_one_eq : transverse 1 = AlgHom.id ℂ (Polynomials 2) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [transverse, aeval_X]

theorem lifted_chartSpan_exact (n D m b : ℕ) (hD : 0 < D) :
    Attainable 2 b ((chartSpan n D).map (transverse (2 ^ m)).toLinearMap) ↔
      size n D - 2 + m ≤ b := by
  cases m with
  | zero => simpa [transverse_one_eq] using chartSpan_exact n D b
  | succ m =>
    refine ⟨fun h => lifted_chartSpan_lower n D (m + 1) b hD (Nat.succ_pos _) h, fun h => ?_⟩
    obtain ⟨p, hp⟩ := repeated_square_coordinate (m + 1)
    have hcoord (i : Fin 2) : transverse (2 ^ (m + 1)) (X i) ∈ p.span := by
      fin_cases i
      · simpa [transverse, aeval_X] using hp
      · simpa [transverse, aeval_X] using p.input_mem 1
    apply attainable_budget_mono (show m + 1 + (size n D - 2) ≤ b by omega)
    exact attainable_transport ((chartSpan_exact n D _).mpr le_rfl) p _ hcoord

theorem chartSpan_mono (n : ℕ) {D E : ℕ} (h : D ≤ E) :
    chartSpan n D ≤ chartSpan n E := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j, i⟩, rfl⟩
  let k : Fin (E + 1) := ⟨j.val, Nat.lt_succ_of_le ((Nat.le_of_lt_succ j.isLt).trans h)⟩
  exact Submodule.subset_span (mem_range_self (⟨k, i⟩ : Index n E))

theorem no_finite_support_for_union (n b : ℕ) :
    ¬ Attainable 2 b (⨆ D : ℕ, chartSpan n D) := by
  intro h
  have hl := chartSpan_lower (attainable_of_le (le_iSup (chartSpan n) (b + 2)) h)
  rw [size_formula] at hl
  omega

end Incidence.GradedChartSupport
