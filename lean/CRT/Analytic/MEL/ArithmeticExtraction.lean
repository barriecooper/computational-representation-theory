module

public import CRT.Algebraic.Programs.UnivariateProduct
public import CRT.Analytic.MEL.Augmentation

@[expose] public section

namespace Incidence.MELCircuit

open Complex Polynomial Set MELFiltration MELArithmetic

variable {V : Type} [Fintype V] (D : MELCircuit V)

private noncomputable def mulAt (r : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun v => D.IsReachableMul v ∧ (D.dag.rank v).val = r

private theorem mem_mulAt {r : ℕ} {v : V} :
    v ∈ D.mulAt r ↔ D.IsReachableMul v ∧ (D.dag.rank v).val = r := by
  classical
  simp [mulAt]

private theorem card_succ (r : ℕ) :
    (D.mulBefore (r + 1)).card = (D.mulBefore r).card + (D.mulAt r).card := by
  classical
  have hd : Disjoint (D.mulBefore r) (D.mulAt r) := by
    rw [Finset.disjoint_left]
    intro v hv he
    exact (Nat.ne_of_lt (D.mulBefore_mem.mp hv).2) (D.mem_mulAt.mp he).2
  have he : D.mulBefore (r + 1) = D.mulBefore r ∪ D.mulAt r := by
    ext v
    simp only [mulBefore_mem, Finset.mem_union, mem_mulAt, ← and_or_left]
    exact and_congr_right fun _ =>
      ⟨fun h => lt_or_eq_of_le (Nat.le_of_lt_succ h),
        fun h => (h.elim le_of_lt le_of_eq).trans_lt (Nat.lt_succ_self r)⟩
  rw [he, Finset.card_union_of_disjoint hd]

private theorem augment_span {F : V → Functions} (A : V → ℂ[X])
    (hA : ∀ v, D.dag.Reachable v → Augments (F v) (A v))
    (p : Program n) {r : ℕ}
    (hp : ∀ v, D.dag.Reachable v → (D.dag.rank v).val < r → A v ∈ p.span)
    {g : Functions} (hg : g ∈ D.spanBefore F r) :
    ∃ q ∈ p.span, Augments g q := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    rcases hg with h | ⟨v, hv, hr, rfl⟩
    · have he : g = fun _ => 1 := h
      subst g
      exact ⟨1, p.one_mem, by simpa only [eval_one] using Augments.polynomial 1⟩
    · exact ⟨A v, hp v hv hr, hA v hv⟩
  | zero =>
    exact ⟨0, p.span.zero_mem, by simpa only [eval_zero, Pi.zero_def] using Augments.polynomial 0⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨a, ha, haa⟩ := ha
    obtain ⟨b, hb, hbb⟩ := hb
    exact ⟨a + b, p.span.add_mem ha hb, haa.add hbb⟩
  | smul c _ _ ha =>
    obtain ⟨a, ha, haa⟩ := ha
    exact ⟨c • a, p.span.smul_mem c ha, haa.scale c⟩

private theorem prefix_program (hB : PolynomialExponentialIndependence) {f : Functions}
    (b : D.Assignment univ f) (A : V → ℂ[X])
    (hA : ∀ v, D.dag.Reachable v → Augments (b.value v) (A v)) (r : ℕ) :
    ∃ p : Program (D.mulBefore r).card,
      ∀ v, D.dag.Reachable v → (D.dag.rank v).val < r → A v ∈ p.span := by
  induction r with
  | zero =>
    have he : D.mulBefore 0 = ∅ := by ext; simp [mulBefore_mem]
    rw [he, Finset.card_empty]
    exact ⟨.empty, fun _ _ hr => False.elim (Nat.not_lt_zero _ hr)⟩
  | succ r ih =>
    obtain ⟨p, hp⟩ := ih
    have harg {v op k} (hv : D.dag.Reachable v) (hr : (D.dag.rank v).val = r)
        (h : D.dag.node v = .gate op k) (i : Fin op.arity) :
        D.arg b.value h i ∈ D.spanBefore b.value r := by
      apply (D.spanBefore b.value r).smul_mem
      exact D.value_mem_spanBefore _ (D.operand_reachable hv _)
        (hr ▸ D.dag.operand_lt v (D.port h i))
    have heval (v : V) (hv : D.dag.Reachable v) (z : ℂ) :=
      b.equation v hv z (mem_univ z)
    have hm (v : V) (hv : v ∈ D.mulAt r) :
        ∃ a ∈ p.span, ∃ c ∈ p.span, A v = a * c := by
      obtain ⟨⟨hv, k, he⟩, hr⟩ := D.mem_mulAt.mp hv
      obtain ⟨a, ha, haa⟩ := D.augment_span A hA p hp (harg hv hr he 0)
      obtain ⟨c, hc, hcc⟩ := D.augment_span A hA p hp (harg hv hr he 1)
      have eq : b.value v = D.arg b.value he 0 * D.arg b.value he 1 :=
        funext fun z => (heval v hv z).mul_eq k he
      exact ⟨a, ha, c, hc, (hA v hv).unique hB (eq ▸ haa.mul hcc)⟩
    obtain ⟨q, hq, hmul⟩ := p.schedule (D.mulAt r) A hm
    rw [D.card_succ]
    refine ⟨q, fun v hv ht => ?_⟩
    by_cases hr : (D.dag.rank v).val < r
    · exact hq (hp v hv hr)
    have hr : (D.dag.rank v).val = r := by omega
    have hconstant (c : ℂ) : C c ∈ p.span := by
      simpa [Polynomial.smul_eq_C_mul] using p.span.smul_mem c p.one_mem
    cases he : D.dag.node v with
    | input u =>
      have eq : b.value v = fun z => (X : ℂ[X]).eval z := by
        funext z
        simpa only [eval_X] using (heval v hv z).input_eq u he
      rw [(hA v hv).unique hB (eq ▸ Augments.polynomial X)]
      exact hq p.input_mem
    | scalar c =>
      have eq : b.value v = fun z => (C c).eval z := by
        funext z
        simpa only [eval_C] using (heval v hv z).scalar_eq c he
      rw [(hA v hv).unique hB (eq ▸ Augments.polynomial (C c))]
      exact hq (hconstant c)
    | gate op k =>
      cases op with
      | mul => exact hmul _ (D.mem_mulAt.mpr ⟨⟨hv, k, he⟩, hr⟩)
      | exp =>
        have eq : b.value v = exp ∘ D.arg b.value he 0 :=
          funext fun z => (heval v hv z).exp_eq k he
        have hd : Differentiable ℂ (D.arg b.value he 0) :=
          (differentiableOn_univ.mp (b.holo _ (D.operand_reachable hv (D.port he 0)))).const_mul _
        rw [(hA v hv).unique hB (eq ▸ Augments.exp hd)]
        exact hq (hconstant _)
      | log =>
        have eq : exp ∘ b.value v = D.arg b.value he 0 :=
          funext fun z => (heval v hv z).log_eq k he
        let i := D.port he 0
        let u := D.dag.operand v i
        have hlt : (D.dag.rank u).val < r := hr ▸ D.dag.operand_lt v i
        have hu : HasRep (D.spanBefore b.value ((D.dag.rank u).val + 1))
            (2 ^ (D.mulBefore ((D.dag.rank u).val + 1)).card) (b.value u) :=
          D.representation_at_rank hB b (D.operand_reachable hv i)
        have hrep : HasRep (D.spanBefore b.value r) (2 ^ (D.mulBefore r).card)
            (D.arg b.value he 0) :=
          (hu.scale (D.scale v i : ℂ)).mono (D.spanBefore_mono _ (Nat.succ_le_of_lt hlt))
            (Nat.pow_le_pow_right (by decide)
              (Finset.card_le_card (D.mulBefore_mono (Nat.succ_le_of_lt hlt))))
        have hl := log_mem hB (D.one_mem_spanBefore b.value r)
          (differentiableOn_univ.mp (b.holo _ hv)) (eq.symm ▸ hrep)
        obtain ⟨y, hy, hya⟩ := D.augment_span A hA p hp hl
        rw [(hA v hv).unique hB hya]
        exact hq hy

/-- One product-of-affine-forms instruction per counted reachable MEL
multiplication is sufficient for the polynomial output. -/
theorem extract_product_program (hB : PolynomialExponentialIndependence) (p : ℂ[X])
    (a : D.Assignment punctured (fun z => p.eval z)) :
    ∃ n ≤ Nat.card {v // D.IsReachableMul v}, ∃ q : Program n, ∃ form : AffineForm n,
      q.output form = p := by
  classical
  obtain ⟨b, _⟩ := D.extend_polynomial p a
  have hex (v : V) (hv : D.dag.Reachable v) : ∃ q, Augments (b.value v) q :=
    (D.representation_at_rank hB b hv).augments
  let A (v : V) : ℂ[X] := if hv : D.dag.Reachable v then (hex v hv).choose else 0
  have hA (v : V) (hv : D.dag.Reachable v) : Augments (b.value v) (A v) := by
    simpa only [A, dite_eq_left hv] using (hex v hv).choose_spec
  obtain ⟨q, hq⟩ := D.prefix_program hB b A hA D.dag.rankBound
  have ha : A D.output ∈ q.span := hq _ D.output_reachable (D.dag.rank _).isLt
  have hval : Augments (fun z => p.eval z) ((D.outputScale : ℂ) • A D.output) := by
    have he : (D.outputScale : ℂ) • b.value D.output = fun z => p.eval z :=
      funext fun z => b.readout z (mem_univ z)
    rw [← he]
    exact (hA _ D.output_reachable).scale _
  have hmem : p ∈ q.span :=
    (hval.unique hB (Augments.polynomial p)) ▸ q.span.smul_mem _ ha
  obtain ⟨form, hf⟩ := (q.mem_span_iff p).mp hmem
  exact ⟨_, D.mulBefore_card_le _, q, form, hf⟩

/-- Any product-instruction lower bound for this precise arithmetic normal form
also bounds the original circuit's distinct reachable multiplication count. -/
theorem reachable_mul_lower_of_product_lower (hB : PolynomialExponentialIndependence)
    (p : ℂ[X]) (a : D.Assignment punctured (fun z => p.eval z)) {k : ℕ}
    (lower : ∀ (n : ℕ) (q : Program n) (form : AffineForm n), q.output form = p → k ≤ n) :
    k ≤ Nat.card {v // D.IsReachableMul v} := by
  obtain ⟨n, hn, q, form, he⟩ := D.extract_product_program hB p a
  exact (lower n q form he).trans hn

#print axioms extract_product_program

end Incidence.MELCircuit
