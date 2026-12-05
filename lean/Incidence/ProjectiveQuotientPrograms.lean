module

public import Incidence.ProjectiveProductPrograms

@[expose] public section

namespace Incidence.ProjectiveProductPrograms

open MvPolynomial Set
open MELMultivariateArithmetic MELMultivariateFiltration
open scoped BigOperators

private noncomputable def reciprocal (A : Polynomials r) : ℕ → Polynomials r
  | 0 => 1
  | n + 1 => 1 + A * reciprocal A n

private theorem reciprocal_identity (A : Polynomials r) (d : ℕ) :
    (1 - A) * reciprocal A d = 1 - A ^ (d + 1) := by
  induction d with
  | zero => simp [reciprocal]
  | succ d ih =>
    simp only [reciprocal, pow_succ]
    linear_combination A * ih

private theorem schedule_reciprocal (p : Program r t) {A : Polynomials r} (ha : A ∈ p.span)
    (d : ℕ) : ∃ q : Program r (t + d), p.span ≤ q.span ∧ reciprocal A d ∈ q.span := by
  induction d with
  | zero => exact ⟨p, le_rfl, p.one_mem⟩
  | succ d ih =>
    obtain ⟨q, hq, hR⟩ := ih
    obtain ⟨f, hf⟩ := (q.mem_span_iff A).mp (hq ha)
    obtain ⟨g, hg⟩ := (q.mem_span_iff _).mp hR
    refine ⟨q.push f g, hq.trans (q.span_push f g), ?_⟩
    rw [reciprocal]
    rw [← hg, ← hf]
    exact (q.push f g).span.add_mem (q.push f g).one_mem (q.product_mem f g)

private theorem component_pow_zero {A : Polynomials r} (hA : homogeneousComponent 0 A = 0)
    {n j : ℕ} (hj : j < n) : homogeneousComponent j (A ^ n) = 0 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [pow_succ, component_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have hs := Finset.mem_antidiagonal.mp hij
    by_cases h : ij.2 = 0
    · simp [h, hA]
    · rw [ih (by omega : ij.1 < n), zero_mul]

private theorem component_exact_quotient {H F G : Polynomials r}
    (hH : homogeneousComponent 0 H = 1) (hF : F = H * G)
    {d j : ℕ} (hj : j ≤ d) :
    homogeneousComponent j (F * reciprocal (1 - H) d) = homogeneousComponent j G := by
  have hA : homogeneousComponent 0 (1 - H) = 0 := by
    rw [map_sub, hH]
    simp [homogeneousComponent_zero]
  have hR : H * reciprocal (1 - H) d = 1 - (1 - H) ^ (d + 1) := by
    have he : 1 - (1 - H) = H := by ring
    exact (congrArg (fun x => x * reciprocal (1 - H) d) he).symm.trans
      (reciprocal_identity (1 - H) d)
  rw [hF, mul_right_comm, hR, sub_mul, one_mul, map_sub]
  have hz : homogeneousComponent j ((1 - H) ^ (d + 1) * G) = 0 := by
    rw [component_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have hs := Finset.mem_antidiagonal.mp hij
    rw [component_pow_zero hA (by omega : ij.1 < d + 1), zero_mul]
  rw [hz, sub_zero]

private theorem sum_components_eq {G : Polynomials r} {d : ℕ} (hG : G.totalDegree ≤ d) :
    (∑ k ∈ Finset.range (d + 1), homogeneousComponent k G) = G := by
  ext u
  rw [coeff_sum]
  have he (k : ℕ) : (homogeneousComponent k G).coeff u =
      if u.degree = k then G.coeff u else 0 := coeff_homogeneousComponent _ _ _
  simp_rw [he]
  by_cases hu : u.degree ≤ d
  · rw [Finset.sum_eq_single u.degree]
    · simp
    · intro b _ h
      simp [Ne.symm h]
    · exact fun hh => (hh (Finset.mem_range.mpr (Nat.lt_succ_of_le hu))).elim
  · have hc : G.coeff u = 0 := coeff_eq_zero_of_totalDegree_lt (show G.totalDegree < u.degree by omega)
    simp [hc]

/-- Simultaneous exact quotients with bounded degree, when the divisor already
has constant term one. Replay the shared geometric inverse and all numerator
products by homogeneous components through d. -/
theorem cancel_normalized {ι : Type} [Fintype ι] (p : TupleProgram r t ι)
    (H : Polynomials r) (hHmem : H ∈ p.program.span) (hH : homogeneousComponent 0 H = 1)
    (G : ι → Polynomials r) (d : ℕ) (hG : ∀ i, (G i).totalDegree ≤ d)
    (hF : ∀ i, p.output i = H * G i) :
    ∃ q : TupleProgram r ((t + d + Fintype.card ι) * ((d + 1) * (d + 2) / 2)) ι,
      q.output = G := by
  classical
  obtain ⟨s, hs, hR⟩ := schedule_reciprocal p.program
    (p.program.span.sub_mem p.program.one_mem hHmem) d
  have hSchedule := s.schedule (Finset.univ : Finset ι)
    (fun i => p.output i * reciprocal (1 - H) d) (fun i _ =>
      ⟨_, hs ((p.program.mem_span_iff _).mpr ⟨p.readout i, rfl⟩), _, hR, rfl⟩)
  rw [Finset.card_univ] at hSchedule
  obtain ⟨u, _, hu⟩ := hSchedule
  obtain ⟨v, hv⟩ := replay_components d u
  apply tuple_of_mem_span v
  intro i
  rw [← sum_components_eq (hG i)]
  apply Submodule.sum_mem
  intro j hj
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← component_exact_quotient hH (hF i) hjd]
  exact mem_componentSpan.mp (hv (hu i (Finset.mem_univ _))) j hjd

private noncomputable def translate (b : Fin r → ℂ) : Polynomials r →ₐ[ℂ] Polynomials r :=
  aeval (fun i => X i + C (b i))

private theorem translate_affine (b : Fin r → ℂ) (i : Fin r) :
    translate b (X i) ∈ (Program.empty : Program r 0).span := by
  let p : Program r 0 := Program.empty
  rw [translate, aeval_X]
  apply p.span.add_mem (p.input_mem i)
  have h := p.span.smul_mem (b i) p.one_mem
  simpa [Algebra.smul_def, algebraMap_eq] using h

private theorem translate_degree (b : Fin r → ℂ) (P : Polynomials r) :
    (translate b P).totalDegree ≤ P.totalDegree := by
  classical
  have hsum : translate b P = ∑ u ∈ P.support, translate b (monomial u (P.coeff u)) := by
    rw [← map_sum, ← P.as_sum]
  rw [hsum]
  apply totalDegree_finsetSum_le
  intro u hu
  rw [translate, aeval_monomial, Finsupp.prod]
  calc
    _ ≤ (algebraMap ℂ (Polynomials r) (P.coeff u)).totalDegree +
        (∏ i ∈ u.support, (X i + C (b i)) ^ u i).totalDegree := totalDegree_mul _ _
    _ ≤ ∑ i ∈ u.support, u i := by
      rw [algebraMap_eq, totalDegree_C, zero_add]
      apply (totalDegree_finsetProd _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (totalDegree_pow _ _).trans
      have hi : (X i + C (b i)).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (by simp)
      simpa using Nat.mul_le_mul_left (u i) hi
    _ ≤ P.totalDegree := Finset.le_sup (f := fun v => v.sum fun _ e => e) hu

private theorem translate_eval (b : Fin r → ℂ) (P : Polynomials r) :
    constantCoeff (translate b P) = eval b P := by
  have h : (aeval (fun _ : Fin r => (0 : ℂ))).comp (translate b) = aeval b := by
    ext i
    simp [translate, aeval_X]
  have he := DFunLike.congr_fun h P
  simpa only [AlgHom.comp_apply, aeval_eq_eval, eval_zero'] using he

private theorem translate_inverse (b : Fin r → ℂ) :
    (translate (-b)).comp (translate b) = AlgHom.id ℂ (Polynomials r) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [translate, aeval_X, add_assoc]

/-- A supplied nonzero factor can be cancelled from every readout at once.
The bound depends on quotient degree and charges all replayed products. -/
theorem cancel_supplied_factor {ι : Type} [Fintype ι] (p : TupleProgram r t ι)
    (H : Polynomials r) (hHmem : H ∈ p.program.span) (hH : H ≠ 0)
    (G : ι → Polynomials r) (d : ℕ) (hG : ∀ i, (G i).totalDegree ≤ d)
    (hF : ∀ i, p.output i = H * G i) :
    ∃ q : TupleProgram r ((t + d + Fintype.card ι) * ((d + 1) * (d + 2) / 2)) ι,
      q.output = G := by
  classical
  have hex : ∃ b : Fin r → ℂ, eval b H ≠ 0 := by
    by_contra! h
    exact hH (MvPolynomial.funext (fun b => by simpa using h b))
  obtain ⟨b, hb⟩ := hex
  let c := (eval b H)⁻¹
  obtain ⟨s, hs⟩ := replay_affine (translate b) (translate_affine b) p.program
  have hout (i : ι) : c • translate b (p.output i) ∈ s.span :=
    s.span.smul_mem _ (hs _ ((p.program.mem_span_iff _).mpr ⟨p.readout i, rfl⟩))
  choose f hf using fun i => (s.mem_span_iff _).mp (hout i)
  let p' : TupleProgram r t ι := ⟨s, f⟩
  let H' := c • translate b H
  have hmem : H' ∈ p'.program.span := s.span.smul_mem _ (hs _ hHmem)
  have hnorm : homogeneousComponent 0 H' = 1 := by
    rw [show H' = c • translate b H from rfl, map_smul, homogeneousComponent_zero]
    change c • C (constantCoeff (translate b H)) = 1
    rw [translate_eval, Algebra.smul_def, algebraMap_eq, ← C_mul]
    simp [c, hb]
  have he (i : ι) : p'.output i = H' * translate b (G i) := by
    change s.output (f i) = _
    rw [hf i, hF i, map_mul, smul_mul_assoc]
  obtain ⟨q, hq⟩ := cancel_normalized p' H' hmem hnorm (fun i => translate b (G i)) d
    (fun i => (translate_degree b _).trans (hG i)) he
  obtain ⟨v, hv⟩ := replay_affine (translate (-b)) (translate_affine (-b)) q.program
  apply tuple_of_mem_span v
  intro i
  have hi : translate (-b) (q.output i) ∈ v.span :=
    hv _ ((q.program.mem_span_iff _).mpr ⟨q.readout i, rfl⟩)
  rw [congrFun hq i] at hi
  have hinv := DFunLike.congr_fun (translate_inverse b) (G i)
  exact (show translate (-b) (translate b (G i)) = G i from hinv) ▸ hi

#print axioms replay_components
#print axioms cancel_supplied_factor

end Incidence.ProjectiveProductPrograms
