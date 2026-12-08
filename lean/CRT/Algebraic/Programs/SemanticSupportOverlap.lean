module

public import CRT.Algebraic.Programs.FilteredSpans

@[expose] public section

namespace Incidence.SemanticSupportOverlap

open MvPolynomial Set
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open FilteredProductSpans
open scoped BigOperators

abbrev P := Polynomials 3
abbrev Space := Submodule ℂ P

noncomputable def affine : Space := (Program.empty : Program 3 0).span

noncomputable def square (i : Fin 3) : P := X i ^ 2

noncomputable def Q : P := square 0 + square 1 + square 2

noncomputable def line (f : P) : Space := Submodule.span ℂ {f}

noncomputable def U : Space := affine ⊔ line (square 0 + square 1) ⊔ line (square 2)
noncomputable def V : Space := affine ⊔ line (square 0 + square 2) ⊔ line (square 1)
noncomputable def I : Space := affine ⊔ line Q
noncomputable def J : Space := affine ⊔ Submodule.span ℂ (range square)

private theorem line_mem (f : P) : f ∈ line f := Submodule.subset_span (mem_singleton _)

private theorem affine_degree {f : P} (hf : f ∈ affine) : f.totalDegree ≤ 1 := by
  obtain ⟨g, rfl⟩ := ((Program.empty : Program 3 0).mem_span_iff _).mp hf
  exact Program.empty.output_degree_le g

private theorem affine_component {f : P} (hf : f ∈ affine) : homogeneousComponent 2 f = 0 :=
  homogeneousComponent_eq_zero _ _ ((affine_degree hf).trans_lt (by decide))

private theorem square_homogeneous (i : Fin 3) : (square i).IsHomogeneous 2 := by
  simpa [square] using (isHomogeneous_X ℂ i).pow 2

private theorem Q_homogeneous : Q.IsHomogeneous 2 :=
  ((square_homogeneous 0).add (square_homogeneous 1)).add (square_homogeneous 2)

private noncomputable def diagonal (i : Fin 3) : P →ₗ[ℂ] ℂ :=
  (aeval (Pi.single i (1 : ℂ))).toLinearMap.comp (homogeneousComponent 2)

private theorem diagonal_affine {f : P} (hf : f ∈ affine) (i : Fin 3) : diagonal i f = 0 := by
  simp [diagonal, affine_component hf]

private theorem diagonal_square (i j : Fin 3) : diagonal i (square j) = if i = j then 1 else 0 := by
  change aeval (Pi.single i (1 : ℂ)) (homogeneousComponent 2 (square j)) = _
  rw [homogeneousComponent_eq_self (square_homogeneous j)]
  by_cases h : i = j
  · subst j
    simp [square]
  · simp [square, h]

private theorem decompose {f g h : P} (hf : f ∈ affine ⊔ line g ⊔ line h) :
    ∃ a ∈ affine, ∃ c d : ℂ, a + c • g + d • h = f := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hf
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact ⟨a, ha, c, d, rfl⟩

theorem intersection_eq : U ⊓ V = I := by
  apply le_antisymm
  · intro f hf
    obtain ⟨a, ha, c, d, hc⟩ := decompose hf.1
    obtain ⟨b, hb, e, g, he⟩ := decompose hf.2
    have h0 := congrArg (diagonal 0) (hc.trans he.symm)
    have h2 := congrArg (diagonal 2) (hc.trans he.symm)
    simp [map_add, diagonal_affine ha, diagonal_affine hb, diagonal_square] at h0 h2
    have hd : d = c := h2.trans h0.symm
    apply Submodule.mem_sup.mpr
    refine ⟨a, ha, c • Q, (line Q).smul_mem _ (line_mem Q), ?_⟩
    simpa [Q, smul_add, add_assoc, hd] using hc
  · apply sup_le
    · exact le_inf (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_left)
    · apply Submodule.span_le.mpr
      rintro _ ⟨rfl⟩
      constructor
      · exact U.add_mem (Submodule.mem_sup_left (Submodule.mem_sup_right (line_mem _))) (Submodule.mem_sup_right (line_mem _))
      · have h : Q = (square 0 + square 2) + square 1 := by unfold Q; abel
        rw [h]
        exact V.add_mem (Submodule.mem_sup_left (Submodule.mem_sup_right (line_mem _))) (Submodule.mem_sup_right (line_mem _))

private theorem square_mem_J (i : Fin 3) : square i ∈ J :=
  Submodule.mem_sup_right (Submodule.subset_span (mem_range_self i))

theorem join_eq : U ⊔ V = J := by
  apply le_antisymm
  · have hA : affine ≤ J := le_sup_left
    have hline {f : P} (hf : f ∈ J) : line f ≤ J :=
      Submodule.span_le.mpr (singleton_subset_iff.mpr hf)
    exact sup_le (sup_le (sup_le hA (hline (J.add_mem (square_mem_J 0) (square_mem_J 1))))
      (hline (square_mem_J 2))) (sup_le (sup_le hA (hline (J.add_mem (square_mem_J 0)
      (square_mem_J 2)))) (hline (square_mem_J 1)))
  · apply sup_le (le_sup_left.trans (le_sup_left.trans le_sup_left))
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hy : square 1 ∈ U ⊔ V := Submodule.mem_sup_right (Submodule.mem_sup_right (line_mem _))
    have hz : square 2 ∈ U ⊔ V := Submodule.mem_sup_left (Submodule.mem_sup_right (line_mem _))
    have hs : square 0 + square 1 ∈ U ⊔ V := Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right (line_mem _)))
    fin_cases i
    · have h := (U ⊔ V).sub_mem hs hy
      rw [add_sub_cancel_right] at h
      exact h
    · exact hy
    · exact hz

private theorem attach_family {ι : Type} [Fintype ι] {W : Space} {b : ℕ}
    (hW : Attainable 3 b W) (F : ι → P) (hF : ∀ i, F i ∈ W)
    (hh : ∀ i, (F i).IsHomogeneous 2) (hi : LinearIndependent ℂ F) :
    Fintype.card ι ≤ b := by
  obtain ⟨t, ht, p, hp⟩ := hW
  obtain ⟨q, hq⟩ := tuple_of_mem_span p F (fun i => hp (hF i))
  exact (card_le_products_of_independent_quadratics q (hq ▸ hh) (hq ▸ hi)).trans ht

private theorem squares_independent : LinearIndependent ℂ square := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  have he := congrArg (diagonal i) h
  simpa [map_sum, diagonal_square, eq_comm] using he

private theorem pair_independent {i j k : Fin 3} (hik : i ≠ k) (hjk : j ≠ k) (hij : i ≠ j) :
    LinearIndependent ℂ (![square i + square j, square k] : Fin 2 → P) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h l
  have h₁ := congrArg (diagonal i) h
  have h₂ := congrArg (diagonal k) h
  fin_cases l
  · simpa [Fin.sum_univ_two, diagonal_square, hij, hik] using h₁
  · simpa [Fin.sum_univ_two, diagonal_square, hik.symm, hjk.symm] using h₂

private theorem pair_lower {i j k : Fin 3} (hik : i ≠ k) (hjk : j ≠ k) (hij : i ≠ j)
    {W : Space} (hW : Attainable 3 b W) (h₁ : square i + square j ∈ W) (h₂ : square k ∈ W) :
    2 ≤ b := by
  have h := attach_family hW ![square i + square j, square k]
    (fun l => by
      fin_cases l
      · exact h₁
      · exact h₂)
    (fun l => by
      fin_cases l
      · exact (square_homogeneous i).add (square_homogeneous j)
      · exact square_homogeneous k)
    (pair_independent hik hjk hij)
  simpa only [Fintype.card_fin] using h

private theorem sum_square_factor (i j : Fin 3) :
    square i + square j = (X i + Complex.I • X j) * (X i - Complex.I • X j) := by
  rw [smul_eq_C_mul]
  have h : (C (σ := Fin 3) Complex.I : P) ^ 2 = -1 := by
    rw [← map_pow, pow_two, Complex.I_mul_I, map_neg, map_one]
  unfold square
  linear_combination (X j : P) ^ 2 * h

private theorem pair_upper (i j k : Fin 3) :
    Attainable 3 2 (affine ⊔ line (square i + square j) ⊔ line (square k)) := by
  let p : Program 3 0 := Program.empty
  have ha := p.span.add_mem (p.input_mem i) (p.span.smul_mem Complex.I (p.input_mem j))
  have hb := p.span.sub_mem (p.input_mem i) (p.span.smul_mem Complex.I (p.input_mem j))
  have hs := p.schedule (Finset.univ : Finset (Fin 2)) ![square i + square j, square k]
    (fun l _ => by
      fin_cases l
      · exact ⟨_, ha, _, hb, sum_square_factor i j⟩
      · exact ⟨_, p.input_mem k, _, p.input_mem k, pow_two _⟩)
  rw [Finset.card_univ, Fintype.card_fin, Nat.zero_add] at hs
  obtain ⟨q, hq, hmem⟩ := hs
  refine ⟨2, le_rfl, q, sup_le (sup_le hq ?_) ?_⟩
  · exact Submodule.span_le.mpr (singleton_subset_iff.mpr (hmem 0 (Finset.mem_univ _)))
  · exact Submodule.span_le.mpr (singleton_subset_iff.mpr (hmem 1 (Finset.mem_univ _)))

theorem U_exact : Attainable 3 b U ↔ 2 ≤ b :=
  ⟨fun h => pair_lower (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
    (by decide) h (Submodule.mem_sup_left (Submodule.mem_sup_right (line_mem _))) (Submodule.mem_sup_right (line_mem _)),
    fun h => attainable_budget_mono h (pair_upper 0 1 2)⟩

theorem V_exact : Attainable 3 b V ↔ 2 ≤ b :=
  ⟨fun h => pair_lower (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1)
    (by decide) h (Submodule.mem_sup_left (Submodule.mem_sup_right (line_mem _))) (Submodule.mem_sup_right (line_mem _)),
    fun h => attainable_budget_mono h (pair_upper 0 2 1)⟩

theorem J_exact : Attainable 3 b J ↔ 3 ≤ b := by
  refine ⟨fun h => ?_, fun hb => ?_⟩
  · simpa only [Fintype.card_fin] using
      attach_family h square square_mem_J square_homogeneous squares_independent
  · let p : Program 3 0 := Program.empty
    have hs := p.schedule (Finset.univ : Finset (Fin 3)) square
      (fun i _ => ⟨_, p.input_mem i, _, p.input_mem i, pow_two _⟩)
    rw [Finset.card_univ, Fintype.card_fin, Nat.zero_add] at hs
    obtain ⟨q, hq, hmem⟩ := hs
    refine ⟨3, hb, q, sup_le hq (Submodule.span_le.mpr ?_)⟩
    rintro _ ⟨i, rfl⟩
    exact hmem i (Finset.mem_univ _)

private theorem eval_homogeneous_linear {f : P} (hf : f.IsHomogeneous 1) :
    ∃ L : (Fin 3 → ℂ) →ₗ[ℂ] ℂ, ∀ z, eval z f = L z := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (linear_homogeneous_mem_inputs hf)
  let L : (Fin 3 → ℂ) →ₗ[ℂ] ℂ := ∑ i, c i • LinearMap.proj i
  refine ⟨L, fun z => ?_⟩
  rw [← hc]
  simp [L, map_sum]

/-- Polarization excludes a rank-three quadratic from a scalar multiple
of a product of two linear forms. -/
theorem Q_not_product {f g : P} (hf : f.IsHomogeneous 1) (hg : g.IsHomogeneous 1) (c : ℂ) :
    Q ≠ c • (f * g) := by
  intro he
  obtain ⟨L, hL⟩ := eval_homogeneous_linear hf
  obtain ⟨M, hM⟩ := eval_homogeneous_linear hg
  let B := L.prod M
  have hker : LinearMap.ker B ≠ ⊥ := by
    intro hz
    have hdim := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hz)
    norm_num [Module.finrank_pi_fintype, Module.finrank_prod] at hdim
  obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hvL : L v = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hv)
  have hvM : M v = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hv)
  have hvalue (z : Fin 3 → ℂ) : eval z Q = c * (L z * M z) := by
    rw [he, smul_eq_C_mul, map_mul, map_mul, eval_C, hL, hM]
  have hzero : eval v Q = 0 := by rw [hvalue, hvL, zero_mul, mul_zero]
  have hshift (z : Fin 3 → ℂ) : eval (v + z) Q = eval z Q := by
    rw [hvalue, hvalue, map_add, map_add, hvL, hvM, zero_add, zero_add]
  apply hvne
  funext i
  have hdir := hshift (Pi.single i 1)
  simp only [Q, square, map_add, map_pow, eval_X] at hzero hdir
  fin_cases i <;> simp at hdir ⊢ <;> linear_combination (hdir - hzero) / 2

private theorem degree_two_empty_product (f g : AffineForm 3 0) :
    homogeneousComponent 2
        ((Program.empty : Program 3 0).output f * Program.empty.output g) =
      homogeneousComponent 1 (Program.empty.output f) * homogeneousComponent 1 (Program.empty.output g) := by
  rw [component_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]
  have hf := homogeneousComponent_eq_zero 2 _ (((Program.empty : Program 3 0).output_degree_le f).trans_lt
    (by decide : (2 : ℕ) ^ 0 < 2))
  have hg := homogeneousComponent_eq_zero 2 _ (((Program.empty : Program 3 0).output_degree_le g).trans_lt
    (by decide : (2 : ℕ) ^ 0 < 2))
  simp [hf, hg]

theorem Q_not_one_product (p : Program 3 1) : Q ∉ p.span := by
  cases p with
  | push q f g =>
    cases q
    intro h
    let R := homogeneousComponent 2
      ((Program.empty : Program 3 0).output f * Program.empty.output g)
    have hspan : ((Program.empty : Program 3 0).push f g).span ≤
        (line R).comap (homogeneousComponent 2) :=
      span_push_le Program.empty f g _ (fun p hp => by
        change homogeneousComponent 2 p ∈ line R
        rw [affine_component hp]
        exact (line R).zero_mem) (line_mem R)
    have hq : homogeneousComponent 2 Q ∈ line R := hspan h
    rw [homogeneousComponent_eq_self Q_homogeneous] at hq
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hq
    exact Q_not_product (homogeneousComponent_mem 1 _) (homogeneousComponent_mem 1 _) c
      (hc.symm.trans (congrArg (fun f : P => c • f) (degree_two_empty_product f g)))

theorem I_exact : Attainable 3 b I ↔ 2 ≤ b := by
  refine ⟨fun h => ?_, fun hb => ?_⟩
  · obtain ⟨t, ht, p, hp⟩ := h
    by_contra! hlt
    have ht' : t = 0 ∨ t = 1 := by omega
    have hQ := hp (Submodule.mem_sup_right (line_mem Q))
    rcases ht' with rfl | rfl
    · cases p
      have hzero := affine_component hQ
      rw [homogeneousComponent_eq_self Q_homogeneous] at hzero
      have hval := congrArg (eval ![1, 0, 0]) hzero
      norm_num [Q, square] at hval
    · exact Q_not_one_product p hQ
  · apply attainable_of_le (show I ≤ U from intersection_eq ▸ inf_le_left)
    exact U_exact.mpr hb

/-- The meet costs two products, while the join costs three and the
two starting spans each cost two. These exact thresholds refute the
semantic-intersection discount. -/
theorem support_not_submodular :
    Attainable 3 2 U ∧ Attainable 3 2 V ∧
      (∀ b, Attainable 3 b (U ⊓ V) ↔ 2 ≤ b) ∧
      (∀ b, Attainable 3 b (U ⊔ V) ↔ 3 ≤ b) ∧
      ¬ Attainable 3 (2 + 2 - 2) (U ⊔ V) := by
  refine ⟨U_exact.mpr le_rfl, V_exact.mpr le_rfl, fun b => ?_, fun b => ?_, ?_⟩
  · rw [intersection_eq, I_exact]
  · rw [join_eq, J_exact]
  · rw [join_eq, J_exact]
    decide

private theorem affine_rank_ge : 4 ≤ Module.finrank ℂ affine := by
  let e : Option (Fin 3) → Fin 3 →₀ ℕ
    | none => 0
    | some i => Finsupp.single i 1
  have hinj : Function.Injective e := by
    intro i j h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        have he := congrArg (fun f : Fin 3 →₀ ℕ => f j) h
        simp [e] at he
    | some i =>
      cases j with
      | none =>
        have he := congrArg (fun f : Fin 3 →₀ ℕ => f i) h
        simp [e] at he
      | some j =>
        by_contra hn
        have hij : j ≠ i := fun he => hn (congrArg some he.symm)
        have he := congrArg (fun f : Fin 3 →₀ ℕ => f i) h
        simp [e, hij] at he
  have hm (i : Option (Fin 3)) : monomial (e i) 1 ∈ affine := by
    cases i with
    | none => exact (Program.empty : Program 3 0).one_mem
    | some i => exact (Program.empty : Program 3 0).input_mem i
  have hi : LinearIndependent ℂ (fun i => monomial (e i) 1 : Option (Fin 3) → P) := by
    simpa only [Function.comp_def, coe_basisMonomials] using
      (basisMonomials (Fin 3) ℂ).linearIndependent.comp _ hinj
  let _ : Module.Finite ℂ affine := attainable_finite (affine_attainable 3 0)
  let B (i : Option (Fin 3)) : affine := ⟨_, hm i⟩
  have hB : LinearIndependent ℂ B := hi.of_comp affine.subtype
  simpa only [Fintype.card_option, Fintype.card_fin] using hB.fintype_card_le_finrank

private theorem pair_span_rank {i j k : Fin 3} (hik : i ≠ k) (hjk : j ≠ k) (hij : i ≠ j) :
    6 ≤ Module.finrank ℂ (affine ⊔ line (square i + square j) ⊔ line (square k) : Space) := by
  let F : Fin 2 → P := ![square i + square j, square k]
  let S := Submodule.span ℂ (range F)
  have hline : line (square i + square j) ⊔ line (square k) = S := by
    apply le_antisymm
    · apply sup_le <;> apply Submodule.span_le.mpr
      · exact singleton_subset_iff.mpr (Submodule.subset_span (mem_range_self (0 : Fin 2)))
      · exact singleton_subset_iff.mpr (Submodule.subset_span (mem_range_self (1 : Fin 2)))
    · apply Submodule.span_le.mpr
      rintro _ ⟨l, rfl⟩
      fin_cases l
      · exact Submodule.mem_sup_left (line_mem _)
      · exact Submodule.mem_sup_right (line_mem _)
  have hS : Module.finrank ℂ S = 2 := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card (pair_independent hik hjk hij)
  have hhom : S ≤ LinearMap.ker (homogeneousComponent 2 - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    have hh : (F l).IsHomogeneous 2 := by
      fin_cases l
      · exact (square_homogeneous i).add (square_homogeneous j)
      · exact square_homogeneous k
    change homogeneousComponent 2 (F l) - F l = 0
    rw [homogeneousComponent_eq_self hh, sub_self]
  have hbot : affine ⊓ S = ⊥ := by
    apply le_antisymm _ bot_le
    intro f h
    have he : homogeneousComponent 2 f - f = 0 := hhom h.2
    rw [affine_component h.1, zero_sub, neg_eq_zero] at he
    rw [he]
    exact Submodule.zero_mem _
  let _ : Module.Finite ℂ affine := attainable_finite (affine_attainable 3 0)
  let _ : Module.Finite ℂ S := Module.Finite.span_of_finite ℂ (finite_range F)
  have he := Submodule.finrank_sup_add_finrank_inf_eq affine S
  rw [hbot, finrank_bot, add_zero, hS, ← hline, ← sup_assoc] at he
  exact he.symm ▸ Nat.add_le_add_right affine_rank_ge 2

theorem U_maximal {W : Space} (h : U ≤ W) (hw : Attainable 3 2 W) : W = U := by
  let _ := attainable_finite hw
  exact (Submodule.eq_of_le_of_finrank_le h ((attainable_finrank hw).trans
    (pair_span_rank (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)))).symm

theorem V_maximal {W : Space} (h : V ≤ W) (hw : Attainable 3 2 W) : W = V := by
  let _ := attainable_finite hw
  exact (Submodule.eq_of_le_of_finrank_le h ((attainable_finrank hw).trans
    (pair_span_rank (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)))).symm

theorem no_common_upper_at_two {W : Space} (hu : U ≤ W) (hv : V ≤ W) :
    ¬ Attainable 3 2 W := by
  intro hw
  have hj := attainable_of_le (sup_le hu hv) hw
  rw [join_eq, J_exact] at hj
  omega

/-- A length-two prefix offering the whole intersection would consume
the entire second budget. A first two-product witness cannot support it. -/
theorem no_full_intersection_prefix (p q : Program 3 2) (hp : U ≤ p.span) (hq : V ≤ q.span)
    (r : Program 3 2) (hr : Prefix r q) :
    ¬ r.span ≤ p.span := by
  intro hs
  obtain ⟨s, hsx, hsy⟩ := replay_suffix hr p hs
  exact no_common_upper_at_two (hp.trans hsx.span_le) (hq.trans hsy) ⟨2, le_rfl, s, le_rfl⟩

end Incidence.SemanticSupportOverlap
