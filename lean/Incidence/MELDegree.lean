module

public import Incidence.MELHolomorphicExtension
public import Incidence.MELExponentialFiltration

@[expose] public section

namespace Incidence.MELCircuit

open Set Complex Polynomial MELFiltration

variable {V : Type} [Fintype V] (D : MELCircuit V)

def IsReachableMul (v : V) : Prop :=
  D.dag.Reachable v ∧ ∃ n, D.dag.node v = .gate .mul n

noncomputable def mulBefore (r : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun v => D.IsReachableMul v ∧ (D.dag.rank v).val < r

/-- The exponent space contains the constant function one and only the
reachable wires strictly below the indicated rank. -/
def spanBefore (F : V → Functions) (r : ℕ) : Submodule ℂ Functions :=
  Submodule.span ℂ ({fun _ => 1} ∪
    {g | ∃ v, D.dag.Reachable v ∧ (D.dag.rank v).val < r ∧ g = F v})

theorem mulBefore_mem {r : ℕ} {v : V} :
    v ∈ D.mulBefore r ↔ D.IsReachableMul v ∧ (D.dag.rank v).val < r := by
  classical
  simp [mulBefore]

theorem mulBefore_mono {r t : ℕ} (h : r ≤ t) : D.mulBefore r ⊆ D.mulBefore t := by
  intro v hv
  obtain ⟨hm, hr⟩ := D.mulBefore_mem.mp hv
  exact D.mulBefore_mem.mpr ⟨hm, hr.trans_le h⟩

theorem spanBefore_mono (F : V → Functions) {r t : ℕ} (h : r ≤ t) :
    D.spanBefore F r ≤ D.spanBefore F t := by
  apply Submodule.span_mono
  rintro g (hg | ⟨v, hv, hr, rfl⟩)
  · exact Or.inl hg
  · exact Or.inr ⟨v, hv, hr.trans_le h, rfl⟩

theorem one_mem_spanBefore (F : V → Functions) (r : ℕ) :
    (fun _ => (1 : ℂ)) ∈ D.spanBefore F r := Submodule.subset_span (Or.inl rfl)

theorem value_mem_spanBefore (F : V → Functions) {r : ℕ} {v : V}
    (hv : D.dag.Reachable v) (hr : (D.dag.rank v).val < r) :
    F v ∈ D.spanBefore F r := Submodule.subset_span (Or.inr ⟨v, hv, hr, rfl⟩)

theorem mulBefore_strict {v : V} (hv : D.IsReachableMul v) :
    (D.mulBefore (D.dag.rank v).val).card < (D.mulBefore ((D.dag.rank v).val + 1)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨D.mulBefore_mono (Nat.le_succ _), ?_⟩
  intro h
  have hm : v ∈ D.mulBefore ((D.dag.rank v).val + 1) :=
    D.mulBefore_mem.mpr ⟨hv, Nat.lt_succ_self _⟩
  exact (Nat.lt_irrefl _) (D.mulBefore_mem.mp (h.symm ▸ hm)).2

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
  apply (Nat.card_le_card_of_injective
    (fun v : {v // D.IsReachableMul v} =>
      (⟨(⟨v.val, by
        obtain ⟨n, hn⟩ := v.property.2
        simp [hn, OperandNode.isGate]⟩ : D.dag.Gate), v.property.1⟩ :
          {g : D.dag.Gate // D.dag.Reachable g.val}))
    (fun _ _ h => Subtype.ext (congrArg (fun g : {g : D.dag.Gate // D.dag.Reachable g.val} =>
      g.val.val) h))).trans
  exact D.reachable_gate_count_le_stored

/-- All earlier reachable wires obey the same cap. A multiplication vertex
strictly increases its prefix count even when its two operands coincide. -/
theorem representation_at_rank (hB : PolynomialExponentialIndependence)
    {f : Functions} (b : D.Assignment univ f) {v : V} (hv : D.dag.Reachable v) :
    HasRep (D.spanBefore b.value ((D.dag.rank v).val + 1))
      (2 ^ (D.mulBefore ((D.dag.rank v).val + 1)).card) (b.value v) := by
  induction hn : (D.dag.rank v).val using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    let W := D.spanBefore b.value n
    let d : ℕ := 2 ^ (D.mulBefore n).card
    have hs : W ≤ D.spanBefore b.value (n + 1) := D.spanBefore_mono _ (Nat.le_succ _)
    have hd : d ≤ 2 ^ (D.mulBefore (n + 1)).card :=
      Nat.pow_le_pow_right (by decide) (Finset.card_le_card (D.mulBefore_mono (Nat.le_succ _)))
    have prior (u : V) (hu : D.dag.Reachable u) (hr : (D.dag.rank u).val < n) :
        HasRep W d (b.value u) :=
      (ih _ hr hu rfl).mono (D.spanBefore_mono _ (by omega))
        (Nat.pow_le_pow_right (by decide) (Finset.card_le_card (D.mulBefore_mono (by omega))))
    have hspan (g : Functions) (hg : g ∈ W) : HasRep W d g := by
      induction hg using Submodule.span_induction with
      | mem g hg =>
        rcases hg with h | ⟨u, hu, hr, rfl⟩
        · have eq : g = fun _ => (1 : ℂ) := h
          rw [eq]
          simpa using HasRep.polynomial W (d := d) 1 (by simp)
        · exact prior u hu hr
      | zero => exact HasRep.zero W d
      | add _ _ _ _ hx hy => exact hx.add hy
      | smul c _ _ hx => exact hx.scale c
    have ha {op k} (h : D.dag.node v = .gate op k) (i : Fin op.arity) :
        D.arg b.value h i ∈ W ∧ Differentiable ℂ (D.arg b.value h i) := by
      have hlt : (D.dag.rank (D.dag.operand v (D.port h i))).val < n := by
        rw [← hn]
        exact D.dag.operand_lt v (D.port h i)
      have hreach := D.operand_reachable hv (D.port h i)
      exact ⟨W.smul_mem _ (D.value_mem_spanBefore _ hreach hlt),
        (differentiableOn_univ.mp (b.holo _ hreach)).const_mul _⟩
    have heq (z : ℂ) := b.equation v hv z (mem_univ z)
    cases he : D.dag.node v with
    | input u =>
      rw [show b.value v = id from funext fun z => (heq z).input_eq u he]
      have hx : HasRep W d id := by
        change HasRep W d (fun z : ℂ => z)
        simpa only [eval_X] using HasRep.polynomial W (d := d) X (by
          rw [natDegree_X]
          exact Nat.one_le_pow _ _ (by decide))
      exact hx.mono hs hd
    | scalar c =>
      rw [show b.value v = fun _ => c from funext fun z => (heq z).scalar_eq c he]
      exact (by simpa using HasRep.polynomial W (d := d) (C c) (by simp) :
        HasRep W d (fun _ => c)).mono hs hd
    | gate op k =>
      cases op with
      | mul =>
        rw [show b.value v = D.arg b.value he 0 * D.arg b.value he 1 from
          funext fun z => (heq z).mul_eq k he]
        have hmul := D.mulBefore_strict (v := v) ⟨hv, ⟨k, he⟩⟩
        rw [hn] at hmul
        refine ((hspan _ (ha he 0).1).mul (hspan _ (ha he 1).1)).mono hs ?_
        rw [show d + d = 2 ^ ((D.mulBefore n).card + 1) by simp [d, pow_succ, Nat.mul_two]]
        exact Nat.pow_le_pow_right (by decide) hmul
      | exp =>
        rw [show b.value v = exp ∘ D.arg b.value he 0 from
          funext fun z => (heq z).exp_eq k he]
        exact (HasRep.exp (d := d) (D.one_mem_spanBefore _ n) (ha he 0).1 (ha he 0).2).mono hs hd
      | log =>
        have he' : exp ∘ b.value v = D.arg b.value he 0 :=
          funext fun z => (heq z).log_eq k he
        have hl : b.value v ∈ W := log_mem hB (D.one_mem_spanBefore _ n)
          (differentiableOn_univ.mp (b.holo _ hv)) (he'.symm ▸ hspan _ (ha he 0).1)
        exact (hspan _ hl).mono hs hd

theorem polynomial_degree_bound (hB : PolynomialExponentialIndependence)
    (p : Polynomial ℂ) (a : D.Assignment punctured (fun z => p.eval z)) :
    p.natDegree ≤ 2 ^ Nat.card {v // D.IsReachableMul v} := by
  have hp : Continuous fun z => p.eval z := by
    clear a
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [eval_add, Pi.add_def] using hp.add hq
    | monomial k c =>
      simpa only [eval_monomial, Pi.pow_apply, id_eq] using (continuous_id.pow k).const_mul c
  obtain ⟨b, _⟩ := D.extend_reachable a hp
  have h := (D.representation_at_rank hB b D.output_reachable).scale (D.outputScale : ℂ)
  have he : (D.outputScale : ℂ) • b.value D.output = fun z => p.eval z :=
    funext fun z => b.readout z (mem_univ z)
  rw [he] at h
  exact (polynomial_degree hB h).trans
    (Nat.pow_le_pow_right (by decide) (D.mulBefore_card_le _))

theorem polynomial_degree_le_stored (hB : PolynomialExponentialIndependence)
    (p : Polynomial ℂ) (a : D.Assignment punctured (fun z => p.eval z)) :
    p.natDegree ≤ 2 ^ D.dag.storedGateCount :=
  (D.polynomial_degree_bound hB p a).trans (Nat.pow_le_pow_right (by decide) D.reachableMul_le_stored)

#print axioms polynomial_degree_bound
#print axioms polynomial_degree_le_stored

end Incidence.MELCircuit
