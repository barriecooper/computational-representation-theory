module

public import CRT.Algebraic.Programs.MultivariateProduct
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.NatAntidiagonal

/-!
# Sharing across outputs

Fix the register bank before choosing the output forms. The cost counts the products in that
single bank even when many outputs use one register. The common span condition below explains
why optimizing each coordinate separately can miss sharing.
-/

@[expose] public section

namespace Incidence.ProjectiveProductPrograms

open Set MvPolynomial
open MELMultivariateArithmetic MELMultivariateFiltration
open scoped BigOperators

/-- All tuple outputs read the same registers. Only the affine output forms vary. -/
structure TupleProgram (r t : ℕ) (ι : Type) where
  program : Program r t
  readout : ι → AffineForm r t

/-- Read coordinate `i` from the common bank. In Sharing the output type has one element, so the
two programs can agree on every readout position even with different bank sizes. -/
noncomputable def TupleProgram.output (p : TupleProgram r t ι) (i : ι) : Polynomials r :=
  p.program.output (p.readout i)

/-- Each requested polynomial may use its own affine coefficients. Requiring membership in one
and the same span is what permits a simultaneous realization at the given product budget. -/
theorem tuple_of_mem_span (p : Program r t) (F : ι → Polynomials r)
    (h : ∀ i, F i ∈ p.span) : ∃ q : TupleProgram r t ι, q.output = F := by
  classical
  choose f hf using fun i => (p.mem_span_iff (F i)).mp (h i)
  exact ⟨⟨p, f⟩, funext hf⟩

theorem span_push_le (p : Program r t) (l h : AffineForm r t)
    (W : Submodule ℂ (Polynomials r)) (hp : p.span ≤ W)
    (hprod : p.output l * p.output h ∈ W) : (p.push l h).span ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun j => ?_) (fun j => ?_)) i
  · simp only [basis, Fin.addCases_left]
    change (1 : Polynomials r) ∈ W
    exact hp p.one_mem
  · simp only [basis, Fin.addCases_left, Fin.addCases_right]
    change X j ∈ W
    exact hp (p.input_mem j)
  · simp only [basis, Fin.addCases_right]
    change (p.push l h).registers j ∈ W
    refine Fin.cases hprod (fun k => ?_) j
    change p.registers k ∈ W
    apply hp
    exact Submodule.subset_span ⟨Fin.natAdd 1 (Fin.natAdd r k), by simp [basis]⟩

theorem image_span_of_prefix {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : Polynomials r →ₗ[ℂ] V) (k : ℕ)
    (hL : ∀ f : Polynomials r, f.totalDegree ≤ 2 ^ k → L f = 0) (p : Program r t) :
    ∃ S : Finset V, S.card ≤ t - k ∧
      p.span ≤ (Submodule.span ℂ (S : Set V)).comap L := by
  classical
  have small {j : ℕ} (q : Program r j) (hj : j ≤ k) :
      q.span ≤ (Submodule.span ℂ (∅ : Set V)).comap L := by
    intro f hf
    obtain ⟨g, rfl⟩ := (q.mem_span_iff _).mp hf
    change L (q.output g) ∈ Submodule.span ℂ (∅ : Set V)
    rw [hL _ ((q.output_degree_le g).trans (Nat.pow_le_pow_right (by decide) hj))]
    exact Submodule.zero_mem _
  induction p with
  | empty =>
    exact ⟨∅, by simp, by simpa only [Finset.coe_empty] using small Program.empty (Nat.zero_le _)⟩
  | @push t p f g ih =>
    by_cases ht : t + 1 ≤ k
    · exact ⟨∅, by simp, by simpa only [Finset.coe_empty] using small (p.push f g) ht⟩
    · obtain ⟨S, hS, hspan⟩ := ih
      let v := L (p.output f * p.output g)
      let W := Submodule.span ℂ (↑(insert v S) : Set V)
      have hcard : (insert v S).card ≤ t + 1 - k := by
        have hc := Finset.card_insert_le v S
        omega
      refine ⟨insert v S, hcard, span_push_le p f g (W.comap L) ?_ ?_⟩
      · exact hspan.trans (Submodule.comap_mono (Submodule.span_mono (by
          intro w hw
          exact Finset.mem_insert_of_mem hw)))
      · exact Submodule.subset_span (Finset.mem_insert_self v S)

/-- If a linear projection kills every value of degree at most `2^k`, the
first `k` product stages provide no independent projected readouts. -/
theorem card_le_products_sub_prefix {V : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι]
    (p : TupleProgram r t ι) (L : Polynomials r →ₗ[ℂ] V) (k : ℕ)
    (hL : ∀ f : Polynomials r, f.totalDegree ≤ 2 ^ k → L f = 0)
    (hi : LinearIndependent ℂ (fun i => L (p.output i))) : Fintype.card ι ≤ t - k := by
  obtain ⟨S, hS, hspan⟩ := image_span_of_prefix L k hL p.program
  let W := Submodule.span ℂ (S : Set V)
  have hmem (i : ι) : L (p.output i) ∈ W :=
    hspan ((p.program.mem_span_iff _).mpr ⟨p.readout i, rfl⟩)
  let _ : Module.Finite ℂ W := Module.Finite.span_of_finite ℂ S.finite_toSet
  have hli : LinearIndependent ℂ (fun i => (⟨L (p.output i), hmem i⟩ : W)) :=
    hi.of_comp W.subtype
  exact hli.fintype_card_le_finrank.trans ((finrank_span_finset_le_card (R := ℂ) S).trans hS)

theorem card_le_products_sub_prefix_of_homogeneous [Fintype ι] (p : TupleProgram r t ι)
    {d k : ℕ} (hkd : 2 ^ k < d) (hdeg : ∀ i, (p.output i).IsHomogeneous d)
    (hi : LinearIndependent ℂ p.output) : Fintype.card ι ≤ t - k := by
  apply card_le_products_sub_prefix p (homogeneousComponent d) k
  · intro f hf
    exact homogeneousComponent_eq_zero d f (hf.trans_lt hkd)
  · have he (i : ι) : homogeneousComponent d (p.output i) = p.output i :=
      homogeneousComponent_eq_self (hdeg i)
    simpa only [he] using hi

/-- One product is needed for each independent homogeneous readout after
the initial stages that cannot yet reach its degree. -/
theorem rank_degree_lower [Fintype ι] [Nonempty ι] (p : TupleProgram r t ι)
    {d : ℕ} (hd : 1 < d) (hdeg : ∀ i, (p.output i).IsHomogeneous d)
    (hi : LinearIndependent ℂ p.output) : Fintype.card ι + (Nat.clog 2 d - 1) ≤ t := by
  have h := card_le_products_sub_prefix_of_homogeneous p (k := Nat.clog 2 d - 1)
    (Nat.pow_pred_clog_lt_self 2 hd) hdeg hi
  have hc := Fintype.card_pos (α := ι)
  omega

theorem card_le_products_of_independent_quadratics [Fintype ι] (p : TupleProgram r t ι)
    (hdeg : ∀ i, (p.output i).IsHomogeneous 2)
    (hi : LinearIndependent ℂ p.output) : Fintype.card ι ≤ t := by
  simpa using card_le_products_sub_prefix_of_homogeneous p (k := 0) (by decide) hdeg hi

theorem coordinate_tuple_zero_products (r : ℕ) :
    ∃ p : TupleProgram r 0 (Fin r), p.output = X :=
  tuple_of_mem_span Program.empty X Program.empty.input_mem

theorem linear_homogeneous_mem_inputs {H : Polynomials r} (hH : H.IsHomogeneous 1) :
    H ∈ Submodule.span ℂ (range (X : Fin r → Polynomials r)) := by
  classical
  nth_rw 1 [H.as_sum]
  apply Submodule.sum_mem
  intro u hu
  have hd := hH (mem_support_iff.mp hu)
  have hmem : u ∈ range (fun i : Fin r => Finsupp.single i 1) := by
    rw [Finsupp.range_single_one]
    change u.degree = 1
    simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hd
  obtain ⟨i, rfl⟩ := hmem
  rw [← C_mul_X_eq_monomial, ← MvPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

private theorem linear_factor_mem_affine {H : Polynomials r} (hH : H.IsHomogeneous 1) :
    H ∈ (Program.empty : Program r 0).span := by
  have h : Submodule.span ℂ (range (X : Fin r → Polynomials r)) ≤
      (Program.empty : Program r 0).span := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Program.empty.input_mem i
  exact h (linear_homogeneous_mem_inputs hH)

/-- A common nonzero linear factor forces one shared product per coordinate. -/
theorem linear_factor_coordinate_tuple_exact {H : Polynomials r} (hH : H.IsHomogeneous 1)
    (hne : H ≠ 0) :
    (∃ p : TupleProgram r r (Fin r), p.output = fun i => H * X i) ∧
      ∀ (t : ℕ) (p : TupleProgram r t (Fin r)), p.output = (fun i => H * X i) → r ≤ t := by
  classical
  constructor
  · obtain ⟨q, _, hq⟩ := (Program.empty : Program r 0).schedule (Finset.univ : Finset (Fin r))
      (fun i => H * X i) (fun i _ => ⟨H, linear_factor_mem_affine hH, X i, Program.empty.input_mem i, rfl⟩)
    have h := tuple_of_mem_span q _ (fun i => hq i (Finset.mem_univ _))
    have ht : 0 + (Finset.univ : Finset (Fin r)).card = r := by
      rw [Finset.card_fin, Nat.zero_add]
    rwa [ht] at h
  · intro t p hp
    have hl : LinearIndependent ℂ (fun i : Fin r => H * X i) := by
      let M : Polynomials r →ₗ[ℂ] Polynomials r :=
        { toFun := fun f => H * f
          map_add' := fun _ _ => mul_add ..
          map_smul' := fun c f => by simp [Algebra.smul_def, mul_left_comm] }
      exact (linearIndependent_X (Fin r) ℂ).map' M
        (LinearMap.ker_eq_bot.mpr (fun _ _ h => mul_left_cancel₀ hne h))
    have hdeg : ∀ i, (p.output i).IsHomogeneous 2 := by
      intro i
      rw [hp]
      exact hH.mul (isHomogeneous_X ℂ i)
    have h := card_le_products_of_independent_quadratics p hdeg (by rw [hp]; exact hl)
    simpa using h

/-- Pointwise base locus on the nonzero affine cone. A supplied common
factor blocks a point or leaves exactly the reduced tuple's obstruction. -/
theorem tuple_nonzero_iff {H : Polynomials r} {F G : ι → Polynomials r}
    (h : ∀ i, F i = H * G i) (z : Fin r → ℂ) :
    (∃ i, eval z (F i) ≠ 0) ↔ eval z H ≠ 0 ∧ ∃ i, eval z (G i) ≠ 0 := by
  simp only [h, map_mul, mul_ne_zero_iff]
  constructor
  · rintro ⟨i, hi, hg⟩
    exact ⟨hi, i, hg⟩
  · rintro ⟨hh, i, hg⟩
    exact ⟨i, hh, hg⟩

/-- Evaluating a substituted polynomial reads the coordinate images first. -/
theorem eval_substitution (φ : Fin r → Polynomials s) (z : Fin s → ℂ)
    (P : Polynomials r) : eval z (aeval φ P) = eval (fun i => eval z (φ i)) P := by
  have h : (aeval z).comp (aeval φ) = aeval (fun i => eval z (φ i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [aeval_X]
  exact DFunLike.congr_fun h P

/-- Replay each target product after the source block supplying its coordinate
images. Every source readout stays available in the resulting block. -/
theorem replay_substitution (source : Program s k) (T : Polynomials r →ₐ[ℂ] Polynomials s)
    (hT : ∀ i, T (X i) ∈ source.span) (target : Program r t) :
    ∃ q : Program s (k + t), source.span ≤ q.span ∧ ∀ f ∈ target.span, T f ∈ q.span := by
  induction target with
  | empty =>
    refine ⟨source, le_rfl, ?_⟩
    change (Program.empty : Program r 0).span ≤ source.span.comap T.toLinearMap
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun j => ?_) (fun j => j.elim0)) i
    · simp only [basis, Fin.addCases_left]
      change T 1 ∈ source.span
      rw [map_one]
      exact source.one_mem
    · simp only [basis, Fin.addCases_left, Fin.addCases_right]
      exact hT j
  | @push t p l h ih =>
    obtain ⟨q, hsource, hq⟩ := ih
    have hl := hq _ ((p.mem_span_iff _).mpr ⟨l, rfl⟩)
    have hh := hq _ ((p.mem_span_iff _).mpr ⟨h, rfl⟩)
    obtain ⟨l', he⟩ := (q.mem_span_iff _).mp hl
    obtain ⟨h', hf⟩ := (q.mem_span_iff _).mp hh
    refine ⟨q.push l' h', hsource.trans (q.span_push l' h'), ?_⟩
    apply span_push_le p l h ((q.push l' h').span.comap T.toLinearMap)
    · exact fun _ hmem => q.span_push l' h' (hq _ hmem)
    · change T (p.output l * p.output h) ∈ (q.push l' h').span
      rw [map_mul, ← he, ← hf]
      exact q.product_mem l' h'

/-- One coordinate block serves every output of the target program. -/
theorem substitute_tuple (source : Program s k) (φ : Fin r → Polynomials s)
    (hφ : ∀ i, φ i ∈ source.span) (target : TupleProgram r t ι) :
    ∃ q : TupleProgram s (k + t) ι, q.output = fun i => aeval φ (target.output i) := by
  obtain ⟨q, _, hq⟩ := replay_substitution source (aeval φ)
    (fun i => by rw [aeval_X]; exact hφ i) target.program
  exact tuple_of_mem_span q _ (fun i =>
    hq _ ((target.program.mem_span_iff _).mpr ⟨target.readout i, rfl⟩))

/-- Affine substitution is replay from an empty coordinate block. -/
theorem replay_affine (T : Polynomials r →ₐ[ℂ] Polynomials s)
    (hT : ∀ i, T (X i) ∈ (Program.empty : Program s 0).span) (p : Program r t) :
    ∃ q : Program s t, ∀ f ∈ p.span, T f ∈ q.span := by
  have h := replay_substitution Program.empty T hT p
  rw [Nat.zero_add] at h
  obtain ⟨q, _, hq⟩ := h
  exact ⟨q, hq⟩

theorem affine_tuple_image (T : Polynomials r →ₐ[ℂ] Polynomials s)
    (hT : ∀ i, T (X i) ∈ (Program.empty : Program s 0).span) (p : TupleProgram r t ι) :
    ∃ q : TupleProgram s t ι, q.output = fun i => T (p.output i) := by
  obtain ⟨q, hq⟩ := replay_affine T hT p.program
  exact tuple_of_mem_span q _ (fun i => hq _ ((p.program.mem_span_iff _).mpr ⟨p.readout i, rfl⟩))

/-- Concrete cancellation: if the quotients are fixed by setting the common
coordinate factor to one, the given product budget suffices after cancellation. -/
theorem cancel_coordinate_of_fixed_quotients (j : Fin r) (p : TupleProgram r t ι)
    (G : ι → Polynomials r) (hF : ∀ i, p.output i = X j * G i)
    (hG : ∀ i, aeval (Function.update (X : Fin r → Polynomials r) j 1) (G i) = G i) :
    ∃ q : TupleProgram r t ι, q.output = G := by
  let T : Polynomials r →ₐ[ℂ] Polynomials r := aeval (Function.update X j 1)
  have hT (i : Fin r) : T (X i) ∈ (Program.empty : Program r 0).span := by
    change aeval (Function.update (X : Fin r → Polynomials r) j 1) (X i) ∈ _
    rw [aeval_X]
    by_cases hi : i = j
    · subst i
      simpa only [Function.update_self] using (Program.empty : Program r 0).one_mem
    · simpa only [Function.update_of_ne hi] using (Program.empty : Program r 0).input_mem i
  obtain ⟨q, hq⟩ := affine_tuple_image T hT p
  refine ⟨q, funext fun i => ?_⟩
  rw [congrFun hq i, hF i, map_mul]
  change aeval (Function.update (X : Fin r → Polynomials r) j 1) (X j) *
    aeval (Function.update (X : Fin r → Polynomials r) j 1) (G i) = G i
  rw [aeval_X, Function.update_self, one_mul, hG i]

/-- A coordinate factor cancels within the original budget for a tuple of
powers of the other coordinates. Powers may share registers in the source. -/
theorem cancel_coordinate_of_other_powers (j : Fin r) (p : TupleProgram r t ι)
    (k : ι → Fin r) (d : ℕ) (hne : ∀ i, k i ≠ j)
    (hF : ∀ i, p.output i = X j * X (k i) ^ d) :
    ∃ q : TupleProgram r t ι, q.output = fun i => X (k i) ^ d := by
  apply cancel_coordinate_of_fixed_quotients j p _ hF
  intro i
  rw [map_pow, aeval_X, Function.update_of_ne (hne i)]

theorem component_mul {r : ℕ} (n : ℕ) (p q : MvPolynomial (Fin r) ℂ) :
    homogeneousComponent n (p * q) =
      ∑ ij ∈ Finset.antidiagonal n, homogeneousComponent ij.1 p * homogeneousComponent ij.2 q := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p p' hp hp' => simp only [add_mul, map_add, hp, hp', Finset.sum_add_distrib]
  | monomial u a =>
    induction q using MvPolynomial.induction_on' with
    | add q q' hq hq' =>
      simp only [mul_add, map_add, hq, hq', Finset.sum_add_distrib]
    | monomial v b =>
      have hmono (i : ℕ) (w : Fin r →₀ ℕ) (c : ℂ) :
          homogeneousComponent i (monomial w c) =
            if i = w.degree then monomial w c else 0 := by
        exact homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)
      rw [monomial_mul_monomial, hmono, map_add]
      by_cases h : u.degree + v.degree = n
      · rw [ite_eq_left h.symm, ← monomial_mul_monomial]
        rw [Finset.sum_eq_single (u.degree, v.degree)]
        · simp [hmono]
        · intro ij hij hne
          by_cases hi : ij.1 = u.degree
          · have hj : ij.2 ≠ v.degree := fun hj => hne (Prod.ext hi hj)
            simp [hmono, hj]
          · simp [hmono, hi]
        · exact fun hn => (hn (Finset.mem_antidiagonal.mpr h)).elim
      · rw [ite_eq_right (Ne.symm h)]
        symm
        apply Finset.sum_eq_zero
        intro ij hij
        by_cases hi : ij.1 = u.degree
        · have hj : ij.2 ≠ v.degree := by
            intro hh
            exact h (by simpa [hi, hh] using Finset.mem_antidiagonal.mp hij)
          simp [hmono, hj]
        · simp [hmono, hi]

private def componentPairs (d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (d + 1)).biUnion Finset.antidiagonal

private theorem mem_componentPairs {d : ℕ} {ij : ℕ × ℕ} :
    ij ∈ componentPairs d ↔ ij.1 + ij.2 ≤ d := by
  simp only [componentPairs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨_, by omega, rfl⟩

private theorem componentPairs_card (d : ℕ) :
    (componentPairs d).card = (d + 1) * (d + 2) / 2 := by
  unfold componentPairs
  rw [Finset.card_biUnion]
  · simp only [Finset.Nat.card_antidiagonal]
    have h (n : ℕ) : (∑ j ∈ Finset.range n, (j + 1)) * 2 = n * (n + 1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Nat.add_mul, ih]
        ring
    rw [← h (d + 1), Nat.mul_div_cancel _ Nat.zero_lt_two]
  · intro i _ j _ hne
    refine Finset.disjoint_left.mpr fun ij hi hj => hne ?_
    exact (Finset.mem_antidiagonal.mp hi).symm.trans (Finset.mem_antidiagonal.mp hj)

noncomputable def componentSpan (d : ℕ) (W : Submodule ℂ (Polynomials r)) :
    Submodule ℂ (Polynomials r) :=
  ⨅ k : Fin (d + 1), W.comap (homogeneousComponent (k : ℕ))

theorem mem_componentSpan {d : ℕ} {W : Submodule ℂ (Polynomials r)} {f : Polynomials r} :
    f ∈ componentSpan d W ↔ ∀ k ≤ d, homogeneousComponent k f ∈ W := by
  unfold componentSpan
  rw [Submodule.mem_iInf]
  exact ⟨fun h k hk => h ⟨k, Nat.lt_succ_of_le hk⟩, fun h k => h k (Nat.le_of_lt_succ k.isLt)⟩

/-- Replay a shared register block while retaining every homogeneous component
through degree d. Affine forms on the old block become componentwise forms. -/
theorem replay_components (d : ℕ) (p : Program r t) :
    ∃ q : Program r (t * ((d + 1) * (d + 2) / 2)),
      p.span ≤ componentSpan d q.span := by
  induction p with
  | empty =>
    rw [Nat.zero_mul]
    refine ⟨Program.empty, Submodule.span_le.mpr ?_⟩
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (Fin.addCases (fun j => ?_) (fun j => j.elim0)) i
    · simp only [basis, Fin.addCases_left]
      apply mem_componentSpan.mpr
      intro k _
      rw [homogeneousComponent_of_mem (isHomogeneous_one (Fin r) ℂ)]
      split
      · exact Program.empty.one_mem
      · exact Program.empty.span.zero_mem
    · simp only [basis, Fin.addCases_left, Fin.addCases_right]
      apply mem_componentSpan.mpr
      intro k _
      rw [homogeneousComponent_of_mem (isHomogeneous_X ℂ j)]
      split
      · exact Program.empty.input_mem j
      · exact Program.empty.span.zero_mem
  | @push t p ℓ h ih =>
    obtain ⟨q, hq⟩ := ih
    have hl := mem_componentSpan.mp (hq ((p.mem_span_iff _).mpr ⟨ℓ, rfl⟩))
    have hh := mem_componentSpan.mp (hq ((p.mem_span_iff _).mpr ⟨h, rfl⟩))
    let v (ij : ℕ × ℕ) :=
      homogeneousComponent ij.1 (p.output ℓ) * homogeneousComponent ij.2 (p.output h)
    obtain ⟨q', hq', hp'⟩ := q.schedule (componentPairs d) v (fun ij hij => by
      have hk := mem_componentPairs.mp hij
      exact ⟨_, hl _ (by omega), _, hh _ (by omega), rfl⟩)
    have hle : (p.push ℓ h).span ≤ componentSpan d q'.span := by
      apply span_push_le
      · intro f hf
        exact mem_componentSpan.mpr fun k hk => hq' (mem_componentSpan.mp (hq hf) k hk)
      · apply mem_componentSpan.mpr
        intro k hk
        rw [component_mul]
        apply Submodule.sum_mem
        intro ij hij
        apply hp'
        exact mem_componentPairs.mpr ((Finset.mem_antidiagonal.mp hij).trans_le hk)
    have hex : ∃ Q : Program r (t * ((d + 1) * (d + 2) / 2) + (componentPairs d).card),
        (p.push ℓ h).span ≤ componentSpan d Q.span := ⟨q', hle⟩
    rw [Nat.succ_mul]
    rw [componentPairs_card] at hex
    exact hex

private theorem cubic_span_of_one_quadratic (Q : Polynomials r) (p : Program r t)
    (hQ : p.span ≤ (Submodule.span ℂ {Q}).comap (homogeneousComponent 2)) :
    p.span ≤ (Submodule.span ℂ (range (fun i : Fin r => Q * X i))).comap (homogeneousComponent 3) := by
  let W := Submodule.span ℂ (range (fun i : Fin r => Q * X i))
  let M : Polynomials r →ₗ[ℂ] Polynomials r :=
    { toFun := fun f => Q * f
      map_add' := fun _ _ => mul_add ..
      map_smul' := fun c f => by simp [Algebra.smul_def, mul_left_comm] }
  have hinput : Submodule.span ℂ (range (X : Fin r → Polynomials r)) ≤ W.comap M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span (mem_range_self i)
  have hlin (f : Polynomials r) : Q * homogeneousComponent 1 f ∈ W :=
    hinput (linear_homogeneous_mem_inputs (homogeneousComponent_mem 1 f))
  have hmix {f g : Polynomials r} (hf : homogeneousComponent 2 f ∈ Submodule.span ℂ {Q}) :
      homogeneousComponent 2 f * homogeneousComponent 1 g ∈ W := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hf
    rw [← hc, smul_mul_assoc]
    exact W.smul_mem c (hlin g)
  have hc (f g : Polynomials r) (hg : homogeneousComponent 3 g ∈ W) :
      homogeneousComponent 0 f * homogeneousComponent 3 g ∈ W := by
    rw [homogeneousComponent_zero, ← smul_eq_C_mul]
    exact W.smul_mem _ hg
  induction p with
  | empty =>
    intro f hf
    obtain ⟨g, rfl⟩ := (Program.empty.mem_span_iff f).mp hf
    change homogeneousComponent 3 (Program.empty.output g) ∈ W
    rw [homogeneousComponent_eq_zero _ _ ((Program.empty.output_degree_le g).trans_lt (by decide))]
    exact W.zero_mem
  | @push t p f g ih =>
    have hpQ := (p.span_push f g).trans hQ
    have hpW := ih hpQ
    have hf := (p.mem_span_iff _).mpr ⟨f, rfl⟩
    have hg := (p.mem_span_iff _).mpr ⟨g, rfl⟩
    apply span_push_le p f g (W.comap (homogeneousComponent 3)) hpW
    change homogeneousComponent 3 (p.output f * p.output g) ∈ W
    rw [component_mul]
    apply Submodule.sum_mem
    rintro ⟨i, j⟩ hij
    have ht := Finset.mem_antidiagonal.mp hij
    have hcases : (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 0) := by
      omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc _ _ (hpW hg)
    · rw [mul_comm]
      exact hmix (hpQ hg)
    · exact hmix (hpQ hf)
    · rw [mul_comm]
      exact hc _ _ (hpW hf)

/-- More than r independent cubic outputs require at least two product
directions beyond the number of outputs. If only one direction is
available in the quadratic slice, its products with the r linear
coordinates span every cubic slice. -/
theorem cubic_rank_lower [Fintype ι] (p : TupleProgram r t ι)
    (hmany : r < Fintype.card ι) (hdeg : ∀ i, (p.output i).IsHomogeneous 3)
    (hi : LinearIndependent ℂ p.output) : Fintype.card ι + 2 ≤ t := by
  by_contra! ht
  classical
  let L := (homogeneousComponent (σ := Fin r) (R := ℂ) 2).prod (homogeneousComponent 3)
  obtain ⟨S, hS, hspan⟩ := image_span_of_prefix L 0 (fun f hf => by
    change (homogeneousComponent 2 f, homogeneousComponent 3 f) = (0, 0)
    exact Prod.ext (homogeneousComponent_eq_zero _ _ (hf.trans_lt (by decide)))
      (homogeneousComponent_eq_zero _ _ (hf.trans_lt (by decide)))) p.program
  let W := Submodule.span ℂ (S : Set (Polynomials r × Polynomials r))
  let _ : Module.Finite ℂ W := Module.Finite.span_of_finite ℂ S.finite_toSet
  let fst := (LinearMap.fst ℂ (Polynomials r) (Polynomials r)).comp W.subtype
  let second := (LinearMap.snd ℂ (Polynomials r) (Polynomials r)).comp
    (W.subtype.comp (LinearMap.ker fst).subtype)
  have hmem (i : ι) : p.output i ∈ p.program.span :=
    (p.program.mem_span_iff _).mpr ⟨p.readout i, rfl⟩
  let readout (i : ι) : LinearMap.ker fst :=
    ⟨⟨L (p.output i), hspan (hmem i)⟩, by
      change homogeneousComponent 2 (p.output i) = 0
      rw [homogeneousComponent_of_mem (hdeg i)]
      simp⟩
  have hk : Fintype.card ι ≤ Module.finrank ℂ (LinearMap.ker fst) := by
    apply LinearIndependent.fintype_card_le_finrank (b := readout)
    apply LinearIndependent.of_comp second
    change LinearIndependent ℂ (fun i => homogeneousComponent 3 (p.output i))
    simpa only [fun i => homogeneousComponent_eq_self (hdeg i)] using hi
  have hw : Module.finrank ℂ W ≤ t := (finrank_span_finset_le_card (R := ℂ) S).trans (by simpa using hS)
  have hrange : Module.finrank ℂ fst.range ≤ 1 := by
    have hr := fst.finrank_range_add_finrank_ker
    omega
  obtain ⟨Q, hQ⟩ := finrank_le_one_iff.mp hrange
  have htwo : p.program.span ≤ (Submodule.span ℂ {Q.val}).comap (homogeneousComponent 2) := by
    intro f hf
    let w : W := ⟨L f, hspan hf⟩
    obtain ⟨c, hc⟩ := hQ ⟨fst w, LinearMap.mem_range_self fst w⟩
    exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
  let V := Submodule.span ℂ (range (fun i : Fin r => Q.val * X i))
  let _ : Module.Finite ℂ V := Module.Finite.span_of_finite ℂ (finite_range _)
  have hV (i : ι) : p.output i ∈ V := by
    have h := cubic_span_of_one_quadratic Q.val p.program htwo (hmem i)
    change homogeneousComponent 3 (p.output i) ∈ V at h
    rwa [homogeneousComponent_eq_self (hdeg i)] at h
  have hl : LinearIndependent ℂ (fun i => (⟨p.output i, hV i⟩ : V)) := hi.of_comp V.subtype
  have hdim : Module.finrank ℂ V ≤ r := by
    simpa only [Set.finrank, Fintype.card_fin, V] using
      finrank_range_le_card (R := ℂ) (fun i : Fin r => Q.val * X i)
  exact (not_le_of_gt hmany) (hl.fintype_card_le_finrank.trans hdim)

#print axioms cancel_coordinate_of_fixed_quotients
#print axioms linear_factor_coordinate_tuple_exact

end Incidence.ProjectiveProductPrograms
