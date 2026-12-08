module

public import CRT.Analytic.MEL.Circuit

@[expose] public section

namespace Incidence
open Set Complex Polynomial
open scoped ENat Topology

namespace MELCircuit

variable {V : Type} [Fintype V] (D : MELCircuit V)
variable {U : Set ℂ} {f : ℂ → ℂ}

def IsLeaf (v : V) : Prop := ∀ op n, D.dag.node v ≠ .gate op n

theorem operand_leaf_of_layer_le_one {v op n} (h : D.dag.node v = .gate op n)
    (hb : D.layer v ≤ 1) (i : Fin op.arity) : D.IsLeaf (D.dag.operand v (D.port h i)) := by
  intro op' n' h'
  have hp := D.layer_pos h'
  have ht := D.operand_layer_lt h (D.port h i)
  omega

theorem leaf_monomial (a : D.Assignment U f) {v : V} (hv : D.dag.Reachable v)
    (hl : D.IsLeaf v) :
    ∃ (c : ℂ) (k : ℕ), k ≤ 1 ∧ EqOn (a.value v) (fun x => c * x ^ k) U := by
  cases h : D.dag.node v with
  | input u =>
    exact ⟨1, 1, le_rfl, fun x hx => by
      simpa using (a.equation v hv x hx).input_eq u h⟩
  | scalar c =>
    exact ⟨c, 0, Nat.zero_le _, fun x hx => by
      simpa using (a.equation v hv x hx).scalar_eq c h⟩
  | gate op n => exact (hl op n h).elim

theorem leaf_arg_monomial (a : D.Assignment U f) {v op n}
    (hv : D.dag.Reachable v) (h : D.dag.node v = .gate op n) (hb : D.layer v ≤ 1)
    (i : Fin op.arity) :
    ∃ (c : ℂ) (k : ℕ), k ≤ 1 ∧ EqOn (D.arg a.value h i) (fun x => c * x ^ k) U := by
  obtain ⟨c, k, hk, he⟩ := D.leaf_monomial a (D.operand_reachable hv (D.port h i))
    (D.operand_leaf_of_layer_le_one h hb i)
  refine ⟨(D.scale v (D.port h i) : ℂ) * c, k, hk, fun x hx => ?_⟩
  simp only [arg, he hx, mul_assoc]

/-- The non-log cases in the first charged layer are independent of the
domain. The supplied condition handles logarithms of scaled leaf monomials. -/
theorem first_layer_form_of_constant_logs (a : D.Assignment U f)
    (hlog : ∀ (c : ℂ) (k : ℕ) (l : ℂ → ℂ), k ≤ 1 → DifferentiableOn ℂ l U →
      EqOn (exp ∘ l) (fun x => c * x ^ k) U → ∃ b : ℂ, EqOn l (fun _ => b) U)
    {v : V} (hv : D.dag.Reachable v) (hb : D.layer v ≤ 1) :
    ∃ (c d : ℂ) (k : ℕ), k ≤ 2 ∧
      EqOn (a.value v) (fun x => c * x ^ k * exp (d * x)) U := by
  have hleaf (hl : D.IsLeaf v) := D.leaf_monomial a hv hl
  have he := a.equation v hv
  cases h : D.dag.node v with
  | input u =>
    obtain ⟨c, k, hk, hm⟩ := hleaf (by simp [IsLeaf, h])
    exact ⟨c, 0, k, by omega, by simpa using hm⟩
  | scalar c =>
    obtain ⟨c, k, hk, hm⟩ := hleaf (by simp [IsLeaf, h])
    exact ⟨c, 0, k, by omega, by simpa using hm⟩
  | gate op n =>
    cases op with
    | mul =>
      obtain ⟨c, k, hk, hc⟩ := D.leaf_arg_monomial a hv h hb 0
      obtain ⟨d, j, hj, hd⟩ := D.leaf_arg_monomial a hv h hb 1
      refine ⟨c * d, 0, k + j, by omega, fun x hx => ?_⟩
      have hh := (he x hx).mul_eq n h
      rw [hh, hc hx, hd hx]
      simp [pow_add]
      ring
    | exp =>
      obtain ⟨c, k, hk, hc⟩ := D.leaf_arg_monomial a hv h hb 0
      have hh (x) (hx : x ∈ U) : a.value v x = exp (c * x ^ k) := by
        simpa only [hc hx] using (he x hx).exp_eq n h
      interval_cases k
      · exact ⟨exp c, 0, 0, by decide, fun x hx => by simpa using hh x hx⟩
      · exact ⟨1, c, 0, by decide, fun x hx => by simpa using hh x hx⟩
    | log =>
      obtain ⟨c, k, hk, hc⟩ := D.leaf_arg_monomial a hv h hb 0
      have hh : EqOn (exp ∘ a.value v) (fun x => c * x ^ k) U :=
        fun x hx => ((he x hx).log_eq n h).trans (hc hx)
      obtain ⟨b, hconst⟩ := hlog c k (a.value v) hk (a.holo v hv) hh
      exact ⟨b, 0, 0, by decide, by simpa using hconst⟩

end MELCircuit

end Incidence
