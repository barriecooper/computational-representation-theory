module

public import CRT.Analytic.MEL.MultivariateExtension
public import CRT.Algebraic.Programs.MultivariateProduct

@[expose] public section

namespace Incidence.MELMultivariateCircuit

open Set Complex MvPolynomial MELMultivariateFiltration MELMultivariateArithmetic

variable {V : Type} [Fintype V] (D : MELMultivariateCircuit r V)

noncomputable def mulBefore (n : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun v => D.IsReachableMul v ∧ (D.dag.rank v).val < n

/-- The exponent space contains the constant function one and only the
reachable wires strictly below the indicated rank. -/
def spanBefore (F : V → Functions r) (n : ℕ) : Submodule ℂ (Functions r) :=
  Submodule.span ℂ ({fun _ => 1} ∪
    {g | ∃ v, D.dag.Reachable v ∧ (D.dag.rank v).val < n ∧ g = F v})

theorem mulBefore_mem {n : ℕ} {v : V} :
    v ∈ D.mulBefore n ↔ D.IsReachableMul v ∧ (D.dag.rank v).val < n := by
  classical
  simp [mulBefore]

theorem spanBefore_mono (F : V → Functions r) {n t : ℕ} (h : n ≤ t) :
    D.spanBefore F n ≤ D.spanBefore F t := by
  apply Submodule.span_mono
  rintro g (hg | ⟨v, hv, hr, rfl⟩)
  · exact Or.inl hg
  · exact Or.inr ⟨v, hv, hr.trans_le h, rfl⟩

theorem one_mem_spanBefore (F : V → Functions r) (n : ℕ) :
    (fun _ => (1 : ℂ)) ∈ D.spanBefore F n := Submodule.subset_span (Or.inl rfl)

theorem value_mem_spanBefore (F : V → Functions r) {n : ℕ} {v : V}
    (hv : D.dag.Reachable v) (hr : (D.dag.rank v).val < n) :
    F v ∈ D.spanBefore F n := Submodule.subset_span (Or.inr ⟨v, hv, hr, rfl⟩)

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

theorem mulBefore_card_le (r : ℕ) :
    (D.mulBefore r).card ≤ Nat.card {v // D.IsReachableMul v} := by
  classical
  rw [← Fintype.card_coe, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective
    (fun v : {v // v ∈ D.mulBefore r} => (⟨v.val, (D.mulBefore_mem.mp v.property).1⟩ :
      {v // D.IsReachableMul v}))
    (fun _ _ h => Subtype.ext (congrArg (fun v : {v // D.IsReachableMul v} => v.val) h))

theorem reachableMul_le_stored :
    Nat.card {v // D.IsReachableMul v} ≤ D.dag.storedGateCount := by
  exact Nat.card_le_card_of_injective
    (fun v : {v // D.IsReachableMul v} =>
      (⟨v.val, by
        obtain ⟨n, hn⟩ := v.property.2
        simp [hn, OperandNode.isGate]⟩ : D.dag.Gate))
    (fun _ _ h => Subtype.ext (congrArg (fun g : D.dag.Gate => g.val) h))

private theorem represent_span {F : V → Functions r} (p : Program r t) {n : ℕ}
    (h : ∀ v, D.dag.Reachable v → (D.dag.rank v).val < n →
      ∃ a ∈ p.span, Represents (D.spanBefore F n) (F v) a)
    {g : Functions r} (hg : g ∈ D.spanBefore F n) :
    ∃ a ∈ p.span, Represents (D.spanBefore F n) g a := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    rcases hg with he | ⟨v, hv, hr, rfl⟩
    · have eq : g = fun _ => 1 := he
      subst g
      exact ⟨1, p.one_mem, by simpa only [map_one] using Represents.polynomial (D.spanBefore F n) 1⟩
    · exact h v hv hr
  | zero => exact ⟨0, p.span.zero_mem, Represents.zero _⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨a, ha, hA⟩ := ha
    obtain ⟨b, hb, hB⟩ := hb
    exact ⟨a + b, p.span.add_mem ha hb, hA.add hB⟩
  | smul c _ _ ha =>
    obtain ⟨a, ha, hA⟩ := ha
    exact ⟨c • a, p.span.smul_mem c ha, hA.scale c⟩

/-- Inductively retain a normalized representation for every earlier reachable
wire and a shared program spanning its augmented polynomial. At a layer all
multiplication factors are in the previous span, so rank ties share no dependency. -/
private theorem prefix_program (hB : PolynomialExponentialIndependence) {f : Functions r}
    (b : D.Assignment univ f) (n : ℕ) :
    ∃ p : Program r (D.mulBefore n).card,
      ∀ v, D.dag.Reachable v → (D.dag.rank v).val < n →
        ∃ a ∈ p.span, Represents (D.spanBefore b.value n) (b.value v) a := by
  classical
  induction n with
  | zero =>
    have he : D.mulBefore 0 = ∅ := by ext; simp [mulBefore_mem]
    rw [he, Finset.card_empty]
    exact ⟨.empty, fun _ _ hr => False.elim (Nat.not_lt_zero _ hr)⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    let W := D.spanBefore b.value n
    have hmono : W ≤ D.spanBefore b.value (n + 1) :=
      D.spanBefore_mono _ (Nat.le_succ _)
    have harg {v op k} (hv : D.dag.Reachable v) (hr : (D.dag.rank v).val = n)
        (h : D.dag.node v = .gate op k) (i : Fin op.arity) :
        D.arg b.value h i ∈ W := by
      apply W.smul_mem
      exact D.value_mem_spanBefore _ (D.operand_reachable hv _)
        (hr ▸ D.dag.operand_lt v (D.port h i))
    have hm (v : V) (hv : v ∈ D.mulAt n) :
        ∃ a ∈ p.span, ∃ c ∈ p.span, Represents W (b.value v) (a * c) := by
      obtain ⟨⟨hv, k, he⟩, hr⟩ := D.mem_mulAt.mp hv
      obtain ⟨a, ha, hA⟩ := D.represent_span p hp (harg hv hr he 0)
      obtain ⟨c, hc, hC⟩ := D.represent_span p hp (harg hv hr he 1)
      have eq : b.value v = D.arg b.value he 0 * D.arg b.value he 1 :=
        funext fun z => (b.equation v hv z (mem_univ z)).mul_eq k he
      exact ⟨a, ha, c, hc, eq ▸ hA.mul hC⟩
    let A (v : V) : Polynomials r := if hv : v ∈ D.mulAt n then
      (hm v hv).choose * (hm v hv).choose_spec.2.choose else 0
    have hA (v : V) (hv : v ∈ D.mulAt n) : Represents W (b.value v) (A v) := by
      simpa only [A, dite_eq_left hv] using (hm v hv).choose_spec.2.choose_spec.2
    obtain ⟨q, hq, hmul⟩ := p.schedule (D.mulAt n) A (fun v hv =>
      ⟨_, (hm v hv).choose_spec.1, _, (hm v hv).choose_spec.2.choose_spec.1, by simp [A, hv]⟩)
    rw [D.card_succ]
    refine ⟨q, fun v hv ht => ?_⟩
    suffices ∃ a ∈ q.span, Represents W (b.value v) a by
      obtain ⟨a, ha, hrep⟩ := this
      exact ⟨a, ha, hrep.mono hmono⟩
    by_cases hr : (D.dag.rank v).val < n
    · obtain ⟨a, ha, hrep⟩ := hp v hv hr
      exact ⟨a, hq ha, hrep⟩
    have hr : (D.dag.rank v).val = n := by omega
    have heval (z : MELCoordinates r) := b.equation v hv z (mem_univ z)
    have hconstant (c : ℂ) : C c ∈ q.span := by
      simpa only [MvPolynomial.smul_eq_C_mul, mul_one] using q.span.smul_mem c q.one_mem
    cases he : D.dag.node v with
    | input i =>
      have eq : b.value v = fun z => eval z (X i) := by
        funext z
        simpa only [eval_X] using (heval z).input_eq i he
      exact ⟨X i, q.input_mem i, eq ▸ Represents.polynomial W (X i)⟩
    | scalar c =>
      have eq : b.value v = fun z => eval z (C c) := by
        funext z
        simpa only [eval_C] using (heval z).scalar_eq c he
      exact ⟨C c, hconstant c, eq ▸ Represents.polynomial W (C c)⟩
    | gate op k =>
      cases op with
      | mul =>
        have hm' := D.mem_mulAt.mpr ⟨⟨hv, k, he⟩, hr⟩
        exact ⟨A v, hmul _ hm', hA _ hm'⟩
      | exp =>
        have eq : b.value v = exp ∘ D.arg b.value he 0 :=
          funext fun z => (heval z).exp_eq k he
        have hd := differentiableOn_univ.mp (D.arg_holomorphic b hv he 0)
        exact ⟨_, hconstant _, eq ▸ Represents.exp (D.one_mem_spanBefore _ n) (harg hv hr he 0) hd⟩
      | log =>
        have eq : exp ∘ b.value v = D.arg b.value he 0 :=
          funext fun z => (heval z).log_eq k he
        obtain ⟨c, _, hC⟩ := D.represent_span p hp (harg hv hr he 0)
        have hl := Represents.log_mem hB (D.one_mem_spanBefore _ n)
          (differentiableOn_univ.mp (b.holo _ hv)) (eq.symm ▸ hC)
        obtain ⟨a, ha, hrep⟩ := D.represent_span p hp hl
        exact ⟨a, hq ha, hrep⟩

/-- A polynomial readout of an entire witnessed multivariate MEL circuit has
one shared affine-form product instruction per reachable multiplication at most. -/
theorem extract_entire_product_program (hB : PolynomialExponentialIndependence) (P : Polynomials r)
    (b : D.Assignment univ (fun z => eval z P)) :
    ∃ t ≤ Nat.card {v // D.IsReachableMul v}, ∃ p : Program r t, ∃ form : AffineForm r t,
      p.output form = P := by
  obtain ⟨q, hq⟩ := D.prefix_program hB b D.dag.rankBound
  obtain ⟨a, ha, hA⟩ := hq _ D.output_reachable (D.dag.rank _).isLt
  have he : (D.outputScale : ℂ) • b.value D.output = fun z => eval z P :=
    funext fun z => b.readout z (mem_univ z)
  have hreadout : Represents (D.spanBefore b.value D.dag.rankBound) (fun z => eval z P)
      ((D.outputScale : ℂ) • a) :=
    (congrArg (fun g => Represents (D.spanBefore b.value D.dag.rankBound) g
      ((D.outputScale : ℂ) • a)) he).mp (hA.scale _)
  have hp := hreadout.unique hB (Represents.polynomial (D.spanBefore b.value D.dag.rankBound) P)
  have hmem : P ∈ q.span := hp ▸ q.span.smul_mem _ ha
  obtain ⟨form, hf⟩ := (q.mem_span_iff P).mp hmem
  exact ⟨_, D.mulBefore_card_le _, q, form, hf⟩

theorem extract_product_program (hB : PolynomialExponentialIndependence) (S : Finset (Fin r))
    (P : Polynomials r) (a : D.Assignment (MELMultivariate.coordinateDomain S) (fun z => eval z P)) :
    ∃ t ≤ Nat.card {v // D.IsReachableMul v}, ∃ p : Program r t, ∃ form : AffineForm r t,
      p.output form = P := by
  obtain ⟨b, _⟩ := D.extend_polynomial S P a
  exact D.extract_entire_product_program hB P b

theorem extract_product_program_le_stored (hB : PolynomialExponentialIndependence) (S : Finset (Fin r))
    (P : Polynomials r) (a : D.Assignment (MELMultivariate.coordinateDomain S) (fun z => eval z P)) :
    ∃ t ≤ D.dag.storedGateCount, ∃ p : Program r t, ∃ form : AffineForm r t, p.output form = P := by
  obtain ⟨t, ht, p, form, he⟩ := D.extract_product_program hB S P a
  exact ⟨t, ht.trans D.reachableMul_le_stored, p, form, he⟩

theorem reachable_mul_lower_of_product_lower (hB : PolynomialExponentialIndependence) (S : Finset (Fin r))
    (P : Polynomials r) (a : D.Assignment (MELMultivariate.coordinateDomain S) (fun z => eval z P))
    {k : ℕ} (lower : ∀ t (p : Program r t) form, p.output form = P → k ≤ t) :
    k ≤ Nat.card {v // D.IsReachableMul v} := by
  obtain ⟨t, ht, p, form, he⟩ := D.extract_product_program hB S P a
  exact (lower t p form he).trans ht

theorem polynomial_degree_bound (hB : PolynomialExponentialIndependence) (S : Finset (Fin r))
    (P : Polynomials r) (a : D.Assignment (MELMultivariate.coordinateDomain S) (fun z => eval z P)) :
    P.totalDegree ≤ 2 ^ Nat.card {v // D.IsReachableMul v} := by
  obtain ⟨t, ht, p, form, he⟩ := D.extract_product_program hB S P a
  rw [← he]
  exact (p.output_degree_le form).trans (Nat.pow_le_pow_right (by decide) ht)

#print axioms extract_entire_product_program
#print axioms extract_product_program

end Incidence.MELMultivariateCircuit
