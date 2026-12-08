module

public import CRT.Algebraic.Geometry.ProjectiveQuotients
public import CRT.Algebraic.Geometry.Results.KleinianA1Programs

@[expose] public section

namespace Incidence.WeightedChart

open MvPolynomial
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms

private noncomputable def exponents (m n : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 m + Finsupp.single 1 n

private theorem exponents_one (m n : ℕ) : exponents m n 1 = n := by
  simp [exponents]

private theorem exponents_degree (m n : ℕ) : (exponents m n).degree = m + n := by
  rw [exponents, map_add, Finsupp.degree_single, Finsupp.degree_single]

private theorem monomial_pair (m n : ℕ) :
    (X (0 : Fin 2) ^ m * X 1 ^ n : Polynomials 2) = monomial (exponents m n) 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, exponents]

/-- The degree-n monomials for the diagonal scalar action. -/
noncomputable def veronese (n : ℕ) (i : Fin (n + 1)) : Polynomials 2 :=
  X 0 ^ (n - i.val) * X 1 ^ i.val

/-- In the first chart the transverse coordinate has already been supplied. -/
noncomputable def firstProjection (n : ℕ) (i : Fin (n + 1)) : Polynomials 2 :=
  X 0 * X 1 ^ i.val

/-- The second chart reverses the monomial order, using inputs (c,d). -/
noncomputable def secondProjection (n : ℕ) (i : Fin (n + 1)) : Polynomials 2 :=
  firstProjection n i.rev

private theorem veronese_independent (n : ℕ) : LinearIndependent ℂ (veronese n) := by
  have hinj : Function.Injective (fun i : Fin (n + 1) => exponents (n - i.val) i.val) := by
    intro i j h
    apply Fin.ext
    simpa only [exponents_one] using congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
  have he : veronese n = fun i => monomial (exponents (n - i.val) i.val) 1 :=
    funext fun _ => monomial_pair _ _
  rw [he]
  simpa only [Function.comp_def, coe_basisMonomials] using
    (basisMonomials (Fin 2) ℂ).linearIndependent.comp _ hinj

private theorem veronese_homogeneous (n : ℕ) (i : Fin (n + 1)) :
    (veronese n i).IsHomogeneous n := by
  rw [veronese, monomial_pair]
  apply isHomogeneous_monomial
  rw [exponents_degree, Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]

theorem veronese_lower {n : ℕ} (hn : 1 < n) (p : TupleProgram 2 t (Fin (n + 1)))
    (hp : p.output = veronese n) : n + Nat.clog 2 n ≤ t := by
  have h := rank_degree_lower p hn (hp ▸ veronese_homogeneous n) (hp ▸ veronese_independent n)
  have hpos := Nat.clog_pos (b := 2) (by decide) hn
  rw [Fintype.card_fin] at h
  omega

private noncomputable def nonAffinePart : Polynomials 2 →ₗ[ℂ] Polynomials 2 :=
  LinearMap.id - homogeneousComponent 0 - homogeneousComponent 1

private theorem nonAffinePart_low (f : Polynomials 2) (hf : f.totalDegree ≤ 1) :
    nonAffinePart f = 0 := by
  have h := sum_components_eq hf
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  change f - homogeneousComponent 0 f - homogeneousComponent 1 f = 0
  rw [← sub_add_eq_sub_sub, h, sub_self]

private theorem nonAffinePart_chart (i : ℕ) :
    nonAffinePart (X 0 * X 1 ^ (i + 1)) = X 0 * X 1 ^ (i + 1) := by
  let f : Polynomials 2 := X 0 * X 1 ^ (i + 1)
  have hdeg : f.IsHomogeneous (1 + (i + 1)) := by
    exact (isHomogeneous_X ℂ (0 : Fin 2)).mul (by
      simpa using (isHomogeneous_X ℂ (1 : Fin 2)).pow (i + 1))
  change f - homogeneousComponent 0 f - homogeneousComponent 1 f = f
  rw [homogeneousComponent_of_mem hdeg, homogeneousComponent_of_mem hdeg]
  simp

private theorem firstProjection_block (n : ℕ) :
    ∃ p : Program 2 n, ∀ i ≤ n, X 0 * X 1 ^ i ∈ p.span := by
  induction n with
  | zero =>
    refine ⟨Program.empty, ?_⟩
    intro i hi
    have he : i = 0 := by omega
    simpa [he] using (Program.empty : Program 2 0).input_mem 0
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨f, hf⟩ := (p.mem_span_iff _).mp (hp n le_rfl)
    obtain ⟨g, hg⟩ := (p.mem_span_iff _).mp (p.input_mem 1)
    refine ⟨p.push f g, fun i hi => ?_⟩
    by_cases hn : i ≤ n
    · exact p.span_push f g (hp i hn)
    · obtain rfl : i = n + 1 := by omega
      rw [pow_succ, ← mul_assoc, ← hf, ← hg]
      exact p.product_mem f g

private theorem firstProjection_lower (p : TupleProgram 2 t (Fin (n + 1)))
    (hp : p.output = firstProjection n) : n ≤ t := by
  let q : TupleProgram 2 t (Fin n) := ⟨p.program, fun i => p.readout i.succ⟩
  have he (i : Fin n) : nonAffinePart (q.output i) = monomial (exponents 1 (i.val + 1)) 1 := by
    change nonAffinePart (p.output i.succ) = _
    rw [congrFun hp i.succ]
    unfold firstProjection
    rw [Fin.val_succ, nonAffinePart_chart, ← monomial_pair, pow_one]
  have hi : Function.Injective (fun i : Fin n => exponents 1 (i.val + 1)) := by
    intro i j h
    apply Fin.ext
    exact Nat.succ.inj (by simpa only [exponents_one] using congrArg (fun e : Fin 2 →₀ ℕ => e 1) h)
  have hl : LinearIndependent ℂ (fun i => nonAffinePart (q.output i)) := by
    simpa only [he, Function.comp_def, coe_basisMonomials] using
      (basisMonomials (Fin 2) ℂ).linearIndependent.comp _ hi
  simpa using card_le_products_sub_prefix q nonAffinePart 0 nonAffinePart_low hl

theorem firstProjection_exact (n : ℕ) :
    (∃ p : TupleProgram 2 n (Fin (n + 1)), p.output = firstProjection n) ∧
      ∀ t (p : TupleProgram 2 t (Fin (n + 1))), p.output = firstProjection n → n ≤ t := by
  refine ⟨?_, fun _ => firstProjection_lower⟩
  obtain ⟨p, hp⟩ := firstProjection_block n
  exact tuple_of_mem_span p _ (fun i => hp i.val (Nat.le_of_lt_succ i.isLt))

theorem secondProjection_exact (n : ℕ) :
    (∃ p : TupleProgram 2 n (Fin (n + 1)), p.output = secondProjection n) ∧
      ∀ t (p : TupleProgram 2 t (Fin (n + 1))), p.output = secondProjection n → n ≤ t := by
  constructor
  · obtain ⟨p, hp⟩ := (firstProjection_exact n).1
    refine ⟨⟨p.program, fun i => p.readout i.rev⟩, funext fun i => ?_⟩
    exact congrFun hp i.rev
  · intro t p hp
    apply firstProjection_lower (p := ⟨p.program, fun i => p.readout i.rev⟩)
    funext i
    change p.output i.rev = _
    rw [congrFun hp i.rev, secondProjection, Fin.rev_rev]

/-- A block containing degree-m monomials can be doubled by one layer
of 2m+1 products, sharing all the inputs to that layer. -/
theorem veronese_double (p : Program 2 t) (h : ∀ i, veronese m i ∈ p.span) :
    ∃ q : Program 2 (t + (2 * m + 1)), p.span ≤ q.span ∧
      ∀ i, veronese (2 * m) i ∈ q.span := by
  classical
  let inds := (Finset.univ : Finset (Fin (2 * m + 1)))
  have hs := p.schedule inds (veronese (2 * m)) (fun i _ => by
    let j : Fin (m + 1) := ⟨min i.val m, by omega⟩
    let k : Fin (m + 1) := ⟨i.val - min i.val m, by have := i.isLt; omega⟩
    have hsum : i.val = j.val + k.val := by dsimp [j, k]; omega
    have hi : 2 * m - i.val = (m - j.val) + (m - k.val) := by
      have hj := j.isLt
      have hk := k.isLt
      omega
    refine ⟨_, h j, _, h k, ?_⟩
    rw [veronese, veronese, veronese, hi, hsum]
    simp only [pow_add]
    ring)
  have hcard : inds.card = 2 * m + 1 := by simp [inds]
  rw [hcard] at hs
  obtain ⟨q, hp, hq⟩ := hs
  exact ⟨q, hp, fun i => hq i (Finset.mem_univ i)⟩

theorem veronese_two : veronese 2 = KleinianA1.invariantTuple := by
  funext i
  fin_cases i <;> simp [veronese, KleinianA1.invariantTuple]

theorem firstProjection_two : firstProjection 2 = KleinianA1.projectionX := by
  funext i
  fin_cases i <;> simp [firstProjection, KleinianA1.projectionX]

theorem secondProjection_two : secondProjection 2 = KleinianA1.projectionY := by
  funext i
  fin_cases i <;> simp [secondProjection, firstProjection, Fin.rev, KleinianA1.projectionY]

/-- Advancing one degree costs one product per new monomial, using only
the previous layer and the original inputs. -/
private theorem veronese_next (p : Program 2 t) (h : ∀ i, veronese m i ∈ p.span) :
    ∃ q : Program 2 (t + (m + 2)), ∀ i, veronese (m + 1) i ∈ q.span := by
  have hs := p.schedule (Finset.univ : Finset (Fin (m + 2))) (veronese (m + 1)) (fun i _ => by
    by_cases hi : i.val ≤ m
    · let j : Fin (m + 1) := ⟨i.val, by omega⟩
      refine ⟨_, p.input_mem 0, _, h j, ?_⟩
      have he : m + 1 - i.val = (m - i.val) + 1 := by omega
      have hj : j.val = i.val := rfl
      rw [veronese, veronese, he, hj, pow_succ]
      ring
    · have he : i.val = m + 1 := by have := i.isLt; omega
      refine ⟨_, p.input_mem 1, _, h (Fin.last m), ?_⟩
      simp [veronese, he, pow_succ, mul_comm])
  rw [Finset.card_univ, Fintype.card_fin] at hs
  obtain ⟨q, _, hq⟩ := hs
  exact ⟨q, fun i => hq i (Finset.mem_univ _)⟩

/-- Doubling from floor(n/2), followed by at most one extra layer, gives
a linear bound for the whole original tuple. -/
theorem veronese_upper (n : ℕ) :
    ∃ t ≤ 4 * n, ∃ p : TupleProgram 2 t (Fin (n + 1)), p.output = veronese n := by
  have hblock (n : ℕ) : ∃ t ≤ 4 * n, ∃ p : Program 2 t, ∀ i, veronese n i ∈ p.span := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 =>
        refine ⟨0, by simp, Program.empty, fun i => ?_⟩
        have hi : i.val = 0 := by have := i.isLt; omega
        simpa [veronese, hi] using (Program.empty : Program 2 0).one_mem
      | 1 =>
        refine ⟨0, by simp, Program.empty, fun i => ?_⟩
        fin_cases i
        · simpa [veronese] using (Program.empty : Program 2 0).input_mem 0
        · simpa [veronese] using (Program.empty : Program 2 0).input_mem 1
      | n + 2 =>
        let m := (n + 2) / 2
        have hm : m < n + 2 := by dsimp [m]; omega
        obtain ⟨t, ht, p, hp⟩ := ih m hm
        obtain ⟨q, _, hq⟩ := veronese_double p hp
        have he : n + 2 = 2 * m ∨ n + 2 = 2 * m + 1 := by dsimp [m]; omega
        rcases he with he | he
        · rw [he]
          exact ⟨_, by dsimp [m] at ht ⊢; omega, q, hq⟩
        · obtain ⟨v, hv⟩ := veronese_next q hq
          rw [he]
          exact ⟨_, by omega, v, hv⟩
  obtain ⟨t, ht, p, hp⟩ := hblock n
  exact ⟨t, ht, tuple_of_mem_span p _ hp⟩

private theorem two_squares :
    ∃ p : Program 2 2, ∀ i : Fin 2, X i ^ 2 ∈ p.span := by
  let p : Program 2 0 := Program.empty
  have hs := p.schedule (Finset.univ : Finset (Fin 2)) (fun i => X i ^ 2)
    (fun i _ => ⟨_, p.input_mem i, _, p.input_mem i, pow_two _⟩)
  rw [Finset.card_univ, Fintype.card_fin, Nat.zero_add] at hs
  obtain ⟨q, _, hq⟩ := hs
  exact ⟨q, fun i => hq i (Finset.mem_univ _)⟩

private theorem veronese_cubic_upper :
    ∃ p : TupleProgram 2 6 (Fin 4), p.output = veronese 3 := by
  obtain ⟨p, hp⟩ := two_squares
  have hs := p.schedule (Finset.univ : Finset (Fin 4)) (veronese 3) (fun i _ => by
    fin_cases i
    · refine ⟨_, hp 0, _, p.input_mem 0, ?_⟩
      change X 0 ^ 3 * X 1 ^ 0 = _
      ring
    · refine ⟨_, hp 0, _, p.input_mem 1, ?_⟩
      change X 0 ^ 2 * X 1 ^ 1 = _
      ring
    · refine ⟨_, hp 1, _, p.input_mem 0, ?_⟩
      change X 0 ^ 1 * X 1 ^ 2 = _
      ring
    · refine ⟨_, hp 1, _, p.input_mem 1, ?_⟩
      change X 0 ^ 0 * X 1 ^ 3 = _
      ring)
  rw [Finset.card_univ, Fintype.card_fin] at hs
  obtain ⟨q, _, hq⟩ := hs
  exact tuple_of_mem_span q _ (fun i => hq i (Finset.mem_univ _))

theorem veronese_cubic_exact :
    (∃ p : TupleProgram 2 6 (Fin 4), p.output = veronese 3) ∧
      ∀ t (p : TupleProgram 2 t (Fin 4)), p.output = veronese 3 → 6 ≤ t := by
  refine ⟨veronese_cubic_upper, fun t p hp => ?_⟩
  have h := cubic_rank_lower p (by decide) (hp ▸ veronese_homogeneous 3) (hp ▸ veronese_independent 3)
  simpa only [Fintype.card_fin] using h

end Incidence.WeightedChart
