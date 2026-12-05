module

public import Incidence.HolomorphicSections
public import Incidence.PolynomialLocalGlobal

@[expose] public section

namespace Incidence
open Set Complex Polynomial
open scoped ENat Topology

inductive MELGate
  | mul | exp | log

abbrev MELGate.arity : MELGate → ℕ
  | .mul => 2
  | .exp | .log => 1

structure MELCircuit (V : Type) [Fintype V] where
  dag : OperandDAG V Unit ℂ MELGate
  arity_eq : ∀ {v op n}, dag.node v = .gate op n → n = op.arity
  singleOutput : dag.outputCount = 1
  scale : ∀ v, dag.Port v → ℂˣ
  outputScale : ℂˣ

namespace MELCircuit

variable {V : Type} [Fintype V] (D : MELCircuit V)

def output : V := D.dag.output ⟨0, by simp [D.singleOutput]⟩

def port {v op n} (h : D.dag.node v = .gate op n) (i : Fin op.arity) :
    D.dag.Port v :=
  Fin.cast (by rw [h, OperandNode.arity, D.arity_eq h]) i

def arg (a : V → ℂ → ℂ) {v op n} (h : D.dag.node v = .gate op n)
    (i : Fin op.arity) (x : ℂ) : ℂ :=
  D.scale v (D.port h i) * a (D.dag.operand v (D.port h i)) x

structure Satisfies (a : V → ℂ → ℂ) (v : V) (x : ℂ) : Prop where
  input_eq : ∀ u, D.dag.node v = .input u → a v x = x
  scalar_eq : ∀ c, D.dag.node v = .scalar c → a v x = c
  mul_eq : ∀ n (h : D.dag.node v = .gate .mul n), a v x = D.arg a h 0 x * D.arg a h 1 x
  exp_eq : ∀ n (h : D.dag.node v = .gate .exp n), a v x = exp (D.arg a h 0 x)
  log_eq : ∀ n (h : D.dag.node v = .gate .log n), exp (a v x) = D.arg a h 0 x

structure Assignment (U : Set ℂ) (f : ℂ → ℂ) where
  value : V → ℂ → ℂ
  holo : ∀ v, D.dag.Reachable v → DifferentiableOn ℂ (value v) U
  equation : ∀ v, D.dag.Reachable v → ∀ x ∈ U, D.Satisfies value v x
  readout : ∀ x ∈ U, (D.outputScale : ℂ) * value D.output x = f x

theorem output_reachable : D.dag.Reachable D.output :=
  ⟨.root ⟨⟨0, by simp [D.singleOutput]⟩, rfl⟩⟩

theorem operand_reachable {v : V} (hv : D.dag.Reachable v) (i : D.dag.Port v) :
    D.dag.Reachable (D.dag.operand v i) :=
  hv.elim fun p => ⟨.step p ⟨i, rfl⟩⟩

/-- Keeping only the output cone can only discard stored gates. -/
theorem reachable_gate_count_le_stored :
    Nat.card {g : D.dag.Gate // D.dag.Reachable g.val} ≤ D.dag.storedGateCount :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

end MELCircuit

structure MELTemplate where
  Vertex : Type
  [finiteVertex : Fintype Vertex]
  circuit : MELCircuit Vertex

attribute [instance] MELTemplate.finiteVertex

/-- Stored charge counts every gate once. Only the output cone needs a
holomorphic lift, and logarithms are specified by the exponential relation. -/
noncomputable def melClass : WitnessClass ℂ ℂ where
  Template := MELTemplate
  cost t := t.circuit.dag.storedGateCount
  realizes t U f := Nonempty (t.circuit.Assignment U f)
  restrict hs := fun ⟨a⟩ => ⟨⟨a.value, fun v hv => (a.holo v hv).mono hs,
    fun v hv _ hx => a.equation v hv _ (hs hx), fun _ hx => a.readout _ (hs hx)⟩⟩
  congr he := fun ⟨a⟩ => ⟨{ a with readout := fun x hx => (a.readout x hx).trans (he hx) }⟩

namespace MELCircuit

variable {V : Type} [Fintype V] (D : MELCircuit V)

noncomputable def gatesThrough (v : V) : Finset D.dag.Gate :=
  Finset.univ.filter fun g => D.dag.rank g.val ≤ D.dag.rank v

/-- A gate's layer counts all stored gates at rank at most its rank. Equal
ranks need no ordering because an operand edge strictly decreases rank. -/
noncomputable def layer (v : V) : ℕ := (D.gatesThrough v).card

theorem layer_le_stored (v : V) : D.layer v ≤ D.dag.storedGateCount := by
  rw [layer, OperandDAG.storedGateCount, Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact Finset.card_filter_le _ _

theorem mem_gatesThrough {v : V} {g : D.dag.Gate} :
    g ∈ D.gatesThrough v ↔ D.dag.rank g.val ≤ D.dag.rank v := by
  unfold gatesThrough
  rw [Finset.mem_filter]
  simp

theorem layer_pos {v op n} (h : D.dag.node v = .gate op n) : 0 < D.layer v := by
  apply Finset.card_pos.mpr
  exact ⟨⟨v, by simp [h, OperandNode.isGate]⟩, D.mem_gatesThrough.mpr le_rfl⟩

theorem operand_layer_lt {v op n} (h : D.dag.node v = .gate op n) (i : D.dag.Port v) :
    D.layer (D.dag.operand v i) < D.layer v := by
  classical
  have hr := D.dag.operand_lt v i
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro g hg
    simp only [gatesThrough, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact hg.trans hr.le
  · intro he
    let g : D.dag.Gate := ⟨v, by simp [h, OperandNode.isGate]⟩
    have hg : g ∈ D.gatesThrough v := D.mem_gatesThrough.mpr le_rfl
    rw [← he] at hg
    exact (not_le_of_gt hr) (D.mem_gatesThrough.mp hg)

end MELCircuit

theorem log_scaled_exponential_affine {c d : ℂ} {k : ℕ} {l : ℂ → ℂ}
    (hl : DifferentiableOn ℂ l punctured)
    (he : EqOn (exp ∘ l) (fun x => c * x ^ k * exp (d * x)) punctured) :
    ∃ b : ℂ, EqOn l (fun x => d * x + b) punctured := by
  let g := fun x => l x - d * x
  have hg : DifferentiableOn ℂ g punctured := hl.sub (differentiableOn_id.const_mul d)
  have hmono : EqOn (exp ∘ g) (fun x => c * x ^ k) punctured := by
    intro x hx
    change exp (l x - d * x) = _
    rw [Complex.exp_sub, show exp (l x) = _ from he hx, mul_div_cancel_right₀ _ (exp_ne_zero _)]
  have hk := log_monomial_exponent_zero hg hmono
  subst k
  have hconst : EqOn (exp ∘ g) (fun _ => c) punctured := by
    simpa only [pow_zero, mul_one] using hmono
  have hh : exp (g 1) = c := hconst punctured_one
  have hc : c ≠ 0 := hh ▸ exp_ne_zero (g 1)
  have hdiff : ∀ x ∈ punctured, deriv g x = 0 := by
    intro x hx
    exact (mul_eq_zero.mp (log_mul_deriv punctured_open hx
      ((hg x hx).differentiableAt (punctured_open.mem_nhds hx)) hconst
      (hasDerivAt_const x c))).resolve_left hc
  refine ⟨g 1, fun x hx => ?_⟩
  have hh := punctured_open.eqOn_of_deriv_eq puncturedPlane_connected.isPreconnected
    hg (differentiableOn_const (g 1)) (fun z hz => by simpa using hdiff z hz) punctured_one rfl hx
  change l x - d * x = g 1 at hh
  linear_combination hh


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

/-- Every reachable value in the first charged layer has this global form.
The complex coefficients stay symbolic, including a possible zero coefficient. -/
theorem first_layer_form (a : D.Assignment punctured f) {v : V}
    (hv : D.dag.Reachable v) (hb : D.layer v ≤ 1) :
    ∃ (c d : ℂ) (k : ℕ), k ≤ 2 ∧
      EqOn (a.value v) (fun x => c * x ^ k * exp (d * x)) punctured := by
  apply D.first_layer_form_of_constant_logs a _ hv hb
  intro c k l _ hl he
  simpa using log_scaled_exponential_affine (c := c) (d := 0) (k := k) hl (by simpa using he)

theorem first_layer_arg_form (a : D.Assignment punctured f) {v op n}
    (hv : D.dag.Reachable v) (h : D.dag.node v = .gate op n) (hb : D.layer v ≤ 2)
    (i : Fin op.arity) :
    ∃ (c d : ℂ) (k : ℕ), k ≤ 2 ∧
      EqOn (D.arg a.value h i) (fun x => c * x ^ k * exp (d * x)) punctured := by
  have ht := D.operand_layer_lt h (D.port h i)
  obtain ⟨c, d, k, hk, he⟩ := D.first_layer_form a
    (D.operand_reachable hv (D.port h i)) (by omega)
  refine ⟨(D.scale v (D.port h i) : ℂ) * c, d, k, hk, fun x hx => ?_⟩
  simp only [arg, he hx, mul_assoc]

/-- In the second layer every output is zero, or is a power of the input
of exponent at most four times a continuous factor nonzero at the origin. -/
theorem second_layer_form (a : D.Assignment punctured f) {v : V}
    (hv : D.dag.Reachable v) (hb : D.layer v ≤ 2) :
    EqOn (a.value v) 0 punctured ∨ ∃ (k : ℕ) (g : ℂ → ℂ), k ≤ 4 ∧
      Continuous g ∧ g 0 ≠ 0 ∧ EqOn (a.value v) (fun x => x ^ k * g x) punctured := by
  have mono {c : ℂ} {k : ℕ} (hk : k ≤ 4)
      (he : EqOn (a.value v) (fun x => c * x ^ k) punctured) :
      EqOn (a.value v) 0 punctured ∨ ∃ (k : ℕ) (g : ℂ → ℂ), k ≤ 4 ∧
        Continuous g ∧ g 0 ≠ 0 ∧ EqOn (a.value v) (fun x => x ^ k * g x) punctured := by
    by_cases hc : c = 0
    · left
      exact fun x hx => by simpa [hc] using he hx
    · exact Or.inr ⟨k, fun _ => c, hk, continuous_const, hc,
        fun x hx => (he hx).trans (mul_comm _ _)⟩
  have hleaf (hl : D.IsLeaf v) := D.leaf_monomial a hv hl
  have he := a.equation v hv
  cases h : D.dag.node v with
  | input u =>
    obtain ⟨c, k, hk, hm⟩ := hleaf (by simp [IsLeaf, h])
    exact mono (by omega) hm
  | scalar c =>
    obtain ⟨c, k, hk, hm⟩ := hleaf (by simp [IsLeaf, h])
    exact mono (by omega) hm
  | gate op n =>
    cases op with
    | mul =>
      obtain ⟨c, d, k, hk, hc⟩ := D.first_layer_arg_form a hv h hb 0
      obtain ⟨b, e, j, hj, hd⟩ := D.first_layer_arg_form a hv h hb 1
      have hh (x) (hx : x ∈ punctured) :
          a.value v x = x ^ (k + j) * (c * b * (exp (d * x) * exp (e * x))) := by
        have hmul := (he x hx).mul_eq n h
        rw [hmul, hc hx, hd hx, pow_add]
        ring
      by_cases hz : c * b = 0
      · left
        exact fun x hx => by simpa [hz] using hh x hx
      · refine Or.inr ⟨k + j, _, by omega, ?_, ?_, hh⟩
        · fun_prop
        · simpa using hz
    | exp =>
      obtain ⟨c, d, k, _, hc⟩ := D.first_layer_arg_form a hv h hb 0
      refine Or.inr ⟨0, fun x => exp (c * x ^ k * exp (d * x)), by decide,
        by fun_prop, exp_ne_zero _, fun x hx => ?_⟩
      simpa only [pow_zero, one_mul, hc hx] using (he x hx).exp_eq n h
    | log =>
      obtain ⟨c, d, k, _, hc⟩ := D.first_layer_arg_form a hv h hb 0
      have hh : EqOn (exp ∘ a.value v) (fun x => c * x ^ k * exp (d * x)) punctured := by
        intro x hx
        simpa only [Function.comp_apply, hc hx] using (he x hx).log_eq n h
      obtain ⟨b, hb'⟩ := log_scaled_exponential_affine (a.holo v hv) hh
      by_cases hz : b = 0
      · exact mono (k := 1) (by decide) (by simpa [hz] using hb')
      · exact Or.inr ⟨0, fun x => d * x + b, by decide, by fun_prop, by simpa using hz,
          by simpa using hb'⟩

end MELCircuit

theorem mel_power8_global_lower : ¬ melClass.Within punctured (fun x => x ^ 8) 2 := by
  rintro ⟨⟨V, D⟩, ⟨a⟩, hc⟩
  have hb : D.layer D.output ≤ 2 := (D.layer_le_stored _).trans hc
  obtain hz | ⟨k, g, hk, hg, hg0, he⟩ :=
    D.second_layer_form a D.output_reachable hb
  · have h := a.readout 1 punctured_one
    rw [hz punctured_one] at h
    simp at h
  · let s : ℂ := D.outputScale
    have hs : s ≠ 0 := Units.ne_zero _
    have hh : EqOn (fun x => s * g x) (fun x => x ^ (8 - k)) punctured := by
      intro x hx
      have h := a.readout x hx
      change s * a.value D.output x = x ^ 8 at h
      rw [he hx] at h
      apply mul_left_cancel₀ (pow_ne_zero k (show x ≠ 0 from hx))
      calc
        x ^ k * (s * g x) = s * (x ^ k * g x) := by ring
        _ = x ^ 8 := h
        _ = _ := by rw [← pow_add, show k + (8 - k) = 8 by omega]
    have hclosed := isClosed_eq ((continuous_const (y := s)).mul hg) (continuous_id.pow (8 - k))
    have h0 := closure_minimal hh hclosed ((dense_compl_singleton (0 : ℂ)) 0)
    exact (mul_ne_zero hs hg0) (h0.trans (zero_pow (by omega)))


namespace MELCircuit

/-- A chain with one input and one gate per step. Both multiplication ports
select the preceding vertex, so each multiplication squares a shared value. -/
def chain {n : ℕ} (op : Fin n → MELGate) (s : Fin n → ℂˣ) : MELCircuit (Fin (n + 1)) where
  dag :=
    { rankBound := n + 1
      rank := id
      node := Fin.cases (.input ()) (fun i => .gate (op i) (op i).arity)
      operand := fun v _ => Fin.cases 0 Fin.castSucc v
      operand_lt := by
        intro v i
        refine Fin.cases ?_ (fun j => ?_) v i
        · exact fun j => j.elim0
        · intro _
          exact Nat.lt_succ_self j.val
      outputCount := 1
      output := fun _ => Fin.last n }
  arity_eq := by
    intro v op' k
    refine Fin.cases ?_ (fun i => ?_) v
    · simp
    · simp only [Fin.cases_succ, OperandNode.gate.injEq]
      rintro ⟨rfl, rfl⟩
      rfl
  singleOutput := rfl
  scale := fun v _ => Fin.cases 1 s v
  outputScale := 1

theorem chain_cost {n : ℕ} (op : Fin n → MELGate) (s : Fin n → ℂˣ) :
    (chain op s).dag.storedGateCount = n := by
  let e : Fin n ≃ (chain op s).dag.Gate :=
    { toFun := fun i => ⟨i.succ, by simp [chain, OperandNode.isGate]⟩
      invFun := fun g => g.val.pred (by
        intro h
        have hg := g.property
        rw [h] at hg
        simp [chain, OperandNode.isGate] at hg)
      left_inv := by intro i; simp
      right_inv := by intro g; apply Subtype.ext; simp }
  rw [OperandDAG.storedGateCount, ← Nat.card_congr e, Nat.card_fin]

def ChainStep (op : MELGate) (w z : ℂ) : Prop :=
  match op with
  | .mul => z = w * w
  | .exp => z = exp w
  | .log => exp z = w

def chain_assignment {n : ℕ} {U : Set ℂ} {f : ℂ → ℂ}
    (op : Fin n → MELGate) (s : Fin n → ℂˣ) (a : Fin (n + 1) → ℂ → ℂ)
    (hh : ∀ v, DifferentiableOn ℂ (a v) U)
    (hinput : EqOn (a 0) id U)
    (hstep : ∀ i x, x ∈ U → ChainStep (op i) ((s i : ℂ) * a i.castSucc x) (a i.succ x))
    (hout : EqOn (a (Fin.last n)) f U) : (chain op s).Assignment U f := by
  refine ⟨a, fun v _ => hh v, ?_, ?_⟩
  · intro v _ x hx
    refine Fin.cases ?_ (fun i => ?_) v
    · have hi : a 0 x = x := hinput hx
      constructor <;> simp [chain, hi]
    · have hs := hstep i x hx
      cases ho : op i <;> simp [ChainStep, ho] at hs <;>
        constructor <;> simp [chain, arg, ho, hs]
  · intro x hx
    simpa [output, chain] using hout hx

theorem chain_within {n : ℕ} {U : Set ℂ} {f : ℂ → ℂ}
    (op : Fin n → MELGate) (s : Fin n → ℂˣ) (a : Fin (n + 1) → ℂ → ℂ)
    (hh : ∀ v, DifferentiableOn ℂ (a v) U)
    (hinput : EqOn (a 0) id U)
    (hstep : ∀ i x, x ∈ U → ChainStep (op i) ((s i : ℂ) * a i.castSucc x) (a i.succ x))
    (hout : EqOn (a (Fin.last n)) f U) : melClass.Within U f n :=
  ⟨⟨_, chain op s⟩, ⟨chain_assignment op s a hh hinput hstep hout⟩, (chain_cost op s).le⟩

end MELCircuit

/-- The fixed log-exp circuit for a positive power. -/
noncomputable def melLogPowerCircuit {m : ℕ} (hm : m ≠ 0) : MELCircuit (Fin 3) :=
  MELCircuit.chain ![.log, .exp] ![1, Units.mk0 (m : ℂ) (by exact_mod_cast hm)]

/-- An actual assignment of the fixed circuit with the supplied logarithm on wire one. -/
noncomputable def melLogPowerAssignment {m : ℕ} (hm : m ≠ 0) {U : Set ℂ} {l : ℂ → ℂ}
    (hl : IsHolomorphicSection exp U l) :
    (melLogPowerCircuit hm).Assignment U (fun z => z ^ m) := by
  let a : Fin 3 → ℂ → ℂ := ![id, l, fun z => z ^ m]
  unfold melLogPowerCircuit
  apply MELCircuit.chain_assignment _ _ a
  · intro v
    fin_cases v
    · exact differentiableOn_id
    · exact hl.1
    · exact differentiableOn_id.pow _
  · exact fun _ _ => rfl
  · intro i z hz
    fin_cases i
    · simpa [MELCircuit.ChainStep, a] using hl.2 hz
    · change z ^ m = exp ((m : ℂ) * l z)
      rw [exp_nat_mul, show exp (l z) = z from hl.2 hz]
  · exact fun _ _ => rfl

theorem mel_power_within_two_of_log {m : ℕ} (hm : m ≠ 0) {U : Set ℂ}
    (h : HasLogSection U) : melClass.Within U (fun z => z ^ m) 2 := by
  obtain ⟨l, hl, he⟩ := h
  exact ⟨⟨_, melLogPowerCircuit hm⟩, ⟨melLogPowerAssignment hm ⟨hl, he⟩⟩,
    (MELCircuit.chain_cost _ _).le⟩

theorem melLogPowerAssignment_value {m : ℕ} (hm : m ≠ 0) {U : Set ℂ} {l : ℂ → ℂ}
    (hl : IsHolomorphicSection exp U l) :
    (melLogPowerAssignment hm hl).value = ![id, l, fun z => z ^ m] := rfl

theorem mel_power_local_upper {m : ℕ} (hm : m ≠ 0) {x : ℂ} (hx : x ∈ punctured) :
    melClass.LocallyWithin punctured (fun z => z ^ m) x 2 := by
  obtain ⟨U, ho, hxU, hsub, h⟩ := local_log_section hx
  exact ⟨⟨U, ho, hxU, hsub⟩, mel_power_within_two_of_log hm h⟩

theorem mel_power8_local_upper {x : ℂ} (hx : x ∈ punctured) :
    melClass.LocallyWithin punctured (fun z => z ^ 8) x 2 :=
  mel_power_local_upper (by decide) hx

theorem mel_power8_global_upper (U : Set ℂ) :
    melClass.Within U (fun x => x ^ 8) 3 := by
  let a : Fin 4 → ℂ → ℂ := ![id, fun x => x ^ 2, fun x => x ^ 4, fun x => x ^ 8]
  apply MELCircuit.chain_within (fun _ => .mul) (fun _ => 1) a
  · intro v
    fin_cases v
    · exact differentiableOn_id
    · exact differentiableOn_id.pow _
    · exact differentiableOn_id.pow _
    · exact differentiableOn_id.pow _
  · exact fun _ _ => rfl
  · intro i x _
    fin_cases i <;> simp [MELCircuit.ChainStep, a] <;> ring
  · exact fun _ _ => rfl

theorem mel_identity_cost (U : Set ℂ) : melClass.intrinsic U id = 0 := by
  apply le_antisymm _ bot_le
  apply (melClass.intrinsic_le_iff (n := 0)).mpr
  exact MELCircuit.chain_within (n := 0) Fin.elim0 Fin.elim0 (fun _ => id)
    (fun _ => differentiableOn_id) (fun _ _ => rfl) (fun i => i.elim0) (fun _ _ => rfl)

theorem mel_power8_global_cost : melClass.intrinsic punctured (fun x => x ^ 8) = 3 := by
  apply le_antisymm
  · exact (melClass.intrinsic_le_iff (n := 3)).mpr (mel_power8_global_upper punctured)
  · have h := lt_of_not_ge fun h => mel_power8_global_lower
      ((melClass.intrinsic_le_iff (n := 2)).mp h)
    exact Order.add_one_le_of_lt h


private theorem entire_eq_of_open {U : Set ℂ} {f g : ℂ → ℂ}
    (ho : IsOpen U) (hn : U.Nonempty) (hf : AnalyticOnNhd ℂ f univ)
    (hg : AnalyticOnNhd ℂ g univ) (he : EqOn f g U) : f = g := by
  obtain ⟨x, hx⟩ := hn
  exact hf.eq_of_eventuallyEq hg (Filter.mem_of_superset (ho.mem_nhds hx) he)

private theorem analytic_monomial (c : ℂ) (k : ℕ) :
    AnalyticOnNhd ℂ (fun x : ℂ => c * x ^ k) univ :=
  fun _ _ => analyticAt_const.mul (analyticAt_id.pow k)

private theorem monomial_not_larger_power {U : Set ℂ} (ho : IsOpen U) (hn : U.Nonempty)
    {c : ℂ} {k m : ℕ} (hk : k < m) :
    ¬ EqOn (fun x => c * x ^ k) (fun x : ℂ => x ^ m) U := by
  intro he
  have hp : C c * X ^ k = (X : ℂ[X]) ^ m :=
    polynomial_eq_of_open ho hn (fun x hx => by simpa using he hx)
  have hd := natDegree_C_mul_X_pow_le c k
  rw [hp, natDegree_X_pow] at hd
  omega

theorem mel_power_zero_budget_lower {m : ℕ} (hm : 1 < m) {U : Set ℂ}
    (ho : IsOpen U) (hn : U.Nonempty) : ¬ melClass.Within U (fun z => z ^ m) 0 := by
  rintro ⟨⟨V, D⟩, ⟨a⟩, hc⟩
  have hleaf : D.IsLeaf D.output := by
    cases h : D.dag.node D.output with
    | input u => simp [MELCircuit.IsLeaf, h]
    | scalar c => simp [MELCircuit.IsLeaf, h]
    | gate op n =>
      exact False.elim ((not_lt_of_ge ((D.layer_le_stored _).trans hc)) (D.layer_pos h))
  obtain ⟨c, k, hk, he⟩ := D.leaf_monomial a D.output_reachable hleaf
  refine monomial_not_larger_power ho hn (c := (D.outputScale : ℂ) * c) (hk.trans_lt hm) ?_
  intro z hz
  simpa [he hz, mul_assoc] using a.readout z hz

private theorem exp_power_not_monomial {U : Set ℂ}
    (ho : IsOpen U) (hn : U.Nonempty) (hU : U ⊆ punctured) {s c : ℂ} (hs : s ≠ 0) {k m : ℕ} (hm : m ≠ 0) :
    ¬ EqOn (fun x => exp (s * x ^ m)) (fun x : ℂ => c * x ^ k) U := by
  intro he
  have hp : C (s * (m : ℂ)) * X ^ m = C (k : ℂ) := by
    apply polynomial_eq_of_open ho hn
    intro x hx
    have hnz : x ≠ 0 := hU hx
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hd := (hasDerivAt_pow (j + 1) x).const_mul s
    have hl := log_monomial_deriv ho hx hnz hd.differentiableAt he
    have hz := (eq_div_iff hnz).mp (hd.unique hl)
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    simp only [Nat.add_sub_cancel] at hz
    rw [pow_succ]
    linear_combination hz
  have hd := congrArg natDegree hp
  rw [natDegree_C_mul_X_pow _ _ (mul_ne_zero hs (by exact_mod_cast hm)), natDegree_C] at hd
  omega

theorem mel_power_local_lower {m : ℕ} (hmgt : 2 < m) {U : Set ℂ}
    (ho : IsOpen U) (hn : U.Nonempty) (hU : U ⊆ punctured) :
    ¬ melClass.Within U (fun x => x ^ m) 1 := by
  rintro ⟨⟨V, D⟩, ⟨a⟩, hc⟩
  let v := D.output
  let s : ℂ := D.outputScale
  have hs : s ≠ 0 := Units.ne_zero _
  have hv : D.dag.Reachable v := D.output_reachable
  have hb : D.layer v ≤ 1 := (D.layer_le_stored _).trans hc
  have hout : EqOn (fun x => s * a.value v x) (fun x => x ^ m) U := a.readout
  have hleaf (hl : D.IsLeaf v) : False := by
    obtain ⟨c, k, hk, hm⟩ := D.leaf_monomial a hv hl
    apply monomial_not_larger_power ho hn (c := s * c) (by omega : k < m)
    intro x hx
    simpa [hm hx, mul_assoc] using hout hx
  cases h : D.dag.node v with
  | input u => exact hleaf (by simp [MELCircuit.IsLeaf, h])
  | scalar c => exact hleaf (by simp [MELCircuit.IsLeaf, h])
  | gate op n =>
    have he := a.equation v hv
    cases op with
    | mul =>
      obtain ⟨c, k, hk, hm⟩ := D.leaf_arg_monomial a hv h hb 0
      obtain ⟨d, j, hj, hd⟩ := D.leaf_arg_monomial a hv h hb 1
      apply monomial_not_larger_power ho hn (c := s * c * d) (by omega : k + j < m)
      intro x hx
      calc
        (s * c * d) * x ^ (k + j) = s * (D.arg a.value h 0 x * D.arg a.value h 1 x) := by
          rw [hm hx, hd hx, pow_add]
          ring
        _ = x ^ m := by rw [← (he x hx).mul_eq n h]; exact hout hx
    | exp =>
      obtain ⟨c, k, _, hm⟩ := D.leaf_arg_monomial a hv h hb 0
      have hh : EqOn (fun x => s * exp (c * x ^ k)) (fun x : ℂ => x ^ m) U := by
        intro x hx
        have hm' : D.arg a.value h 0 x = c * x ^ k := hm hx
        change s * exp (c * x ^ k) = x ^ m
        rw [← hm', ← (he x hx).exp_eq n h]
        exact hout hx
      have hall := entire_eq_of_open ho hn
        (fun x hx => analyticAt_const.mul ((analytic_monomial c k x hx).cexp))
        (fun _ _ => analyticAt_id.pow m) hh
      have hz := congrFun hall 0
      exact (mul_ne_zero hs (exp_ne_zero _)) (hz.trans (zero_pow (by omega)))
    | log =>
      obtain ⟨c, k, _, hm⟩ := D.leaf_arg_monomial a hv h hb 0
      apply exp_power_not_monomial ho hn hU (inv_ne_zero hs) (c := c) (k := k) (by omega : m ≠ 0)
      intro x hx
      have hout' : s * a.value v x = x ^ m := hout hx
      have ha : s⁻¹ * x ^ m = a.value v x := by
        rw [← hout', ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
      change exp (s⁻¹ * x ^ m) = c * x ^ k
      rw [ha, (he x hx).log_eq n h]
      exact hm hx

theorem mel_power8_local_lower {U : Set ℂ} (ho : IsOpen U) (hn : U.Nonempty) (hU : U ⊆ punctured) :
    ¬ melClass.Within U (fun x => x ^ 8) 1 :=
  mel_power_local_lower (by decide) ho hn hU

theorem mel_power8_point_cost {x : ℂ} (hx : x ∈ punctured) :
    melClass.pointCost punctured (fun z => z ^ 8) x = 2 := by
  apply le_antisymm
  · exact (melClass.pointCost_le_iff (n := 2)).mpr (mel_power8_local_upper hx)
  · apply Order.add_one_le_of_lt (x := (1 : ℕ∞))
    apply lt_of_not_ge
    rintro h
    obtain ⟨⟨U, ho, hxU, hU⟩, hw⟩ := (melClass.pointCost_le_iff (n := 1)).mp h
    exact mel_power8_local_lower ho ⟨x, hxU⟩ hU hw

theorem mel_power8_local_cost : melClass.localCost punctured (fun x => x ^ 8) = 2 := by
  rw [WitnessClass.localCost]
  apply le_antisymm
  · exact iSup_le fun x => (mel_power8_point_cost x.property).le
  · exact (mel_power8_point_cost punctured_one).ge.trans (le_iSup (fun x : punctured => melClass.pointCost punctured (fun z => z ^ 8) x.val)
        ⟨1, punctured_one⟩)

theorem mel_power8_connected_gap :
    IsConnected punctured ∧ IsOpen punctured ∧
    melClass.localCost punctured (fun x => x ^ 8) = 2 ∧
    melClass.intrinsic punctured (fun x => x ^ 8) = 3 :=
  ⟨puncturedPlane_connected, punctured_open, mel_power8_local_cost, mel_power8_global_cost⟩

theorem polynomial_power8_comparison :
    polynomialClass.localCost punctured (fun x => x ^ 8) = 3 ∧
    polynomialClass.intrinsic punctured (fun x => x ^ 8) = 3 := by
  have hw : polynomialClass.Within punctured (fun x => x ^ 8) 3 := by
    refine ⟨⟨Fin 4, PolynomialCircuit.squaring 3⟩, ?_, (PolynomialCircuit.stored_squaring 3).le⟩
    intro x _
    change (PolynomialCircuit.squaring 3).polynomial.eval x = x ^ 8
    simp [PolynomialCircuit.polynomial_squaring]
  have hu := (polynomialClass.intrinsic_le_iff (n := 3)).mpr hw
  have he : polynomialClass.intrinsic punctured (fun x => x ^ 8) = 3 := by
    apply le_antisymm hu
    apply Order.add_one_le_of_lt (x := (2 : ℕ∞))
    apply lt_of_not_ge
    intro h
    have hw' := (polynomialClass.intrinsic_le_iff (n := 2)).mp h
    have hl : 3 ≤ 2 := power_budget_lower (n := 3) punctured_open
      ⟨1, punctured_one⟩ (fun _ _ => rfl) hw'
    omega
  exact ⟨(polynomial_no_finite_gap punctured_open ⟨1, punctured_one⟩ (by simp [he])).trans he, he⟩

end Incidence
