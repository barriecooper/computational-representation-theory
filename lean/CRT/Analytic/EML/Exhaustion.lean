module

public import CRT.Analytic.EML.Results.DiskPower
public import CRT.Representations.Sections.IntrinsicCost
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

namespace Incidence

/-- The two leaves are coordinate (0) and literal one (1). Gate indices are
positions in storage order. Each row has two ordered, possibly equal operands. -/
abbrev EMLIndex (n : ℕ) := Fin 2 ⊕ Fin n

namespace EMLIndex

def rank {n : ℕ} : EMLIndex n → Fin (n + 2)
  | .inl leaf => ⟨leaf.val, by have := leaf.isLt; omega⟩
  | .inr gate => ⟨gate.val + 2, by have := gate.isLt; omega⟩

end EMLIndex

structure EMLTable (n : ℕ) where
  operand : Fin n → Fin 2 → EMLIndex n
  earlier : ∀ g p, (operand g p).rank < (EMLIndex.rank (.inr g))
  output : EMLIndex n

/-- A bounded table records its actual number of stored gates. -/
abbrev BoundedEMLTable (s : ℕ) := Σ n : Fin (s + 1), EMLTable n.val

instance (n : ℕ) : Finite (EMLTable n) :=
  Finite.of_injective (fun T => (T.operand, T.output)) (by
    rintro ⟨a, ha, o⟩ ⟨b, hb, p⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl)

instance (s : ℕ) : Finite (BoundedEMLTable s) := by
  unfold BoundedEMLTable
  infer_instance

namespace EMLTable

variable {n : ℕ} (T : EMLTable n)

noncomputable def evalAt (x : ℂ) (v : EMLIndex n) : Option ℂ :=
  match v with
  | .inl leaf => some (if leaf = 0 then x else 1)
  | .inr g => EMLCircuit.gate (evalAt x (T.operand g 0)) (evalAt x (T.operand g 1))
termination_by v.rank.val
decreasing_by all_goals apply T.earlier

noncomputable def eval (x : ℂ) : Option ℂ := T.evalAt x T.output

def widen {s : ℕ} (h : n ≤ s) : EMLIndex n → EMLIndex s
  | .inl l => .inl l
  | .inr g => .inr (Fin.castLE h g)

private theorem rank_widen {s : ℕ} (h : n ≤ s) (v : EMLIndex n) :
    (widen h v).rank.val = v.rank.val := by
  cases v <;> rfl

/-- Add unused gates with two literal-one operands, preserving the output reference. -/
def pad {s : ℕ} (h : n ≤ s) : EMLTable s where
  operand g p := if hg : g.val < n then widen h (T.operand ⟨g.val, hg⟩ p) else .inl 1
  earlier g p := by
    split
    · rename_i hg
      change (widen h (T.operand ⟨g.val, hg⟩ p)).rank.val < g.val + 2
      rw [rank_widen]
      exact T.earlier ⟨g.val, hg⟩ p
    · change 1 < g.val + 2
      omega
  output := widen h T.output

private theorem pad_evalAt {s : ℕ} (h : n ≤ s) (x : ℂ) (v : EMLIndex n) :
    (T.pad h).evalAt x (widen h v) = T.evalAt x v := by
  cases v with
  | inl l => rw [widen, evalAt, evalAt]
  | inr g =>
    have hop (p : Fin 2) :
        (T.pad h).operand (Fin.castLE h g) p = widen h (T.operand g p) := by
      simp [pad, g.isLt]
    rw [widen, evalAt, evalAt, hop, hop, pad_evalAt h x, pad_evalAt h x]
termination_by v.rank.val
decreasing_by all_goals apply T.earlier

/-- Padding preserves the entire partial evaluation, including undefined outputs. -/
theorem pad_eval {s : ℕ} (h : n ≤ s) (x : ℂ) : (T.pad h).eval x = T.eval x :=
  T.pad_evalAt h x T.output

/-- Ignoring the earlier-reference constraints gives an upper bound on the
number of tables at a fixed storage size. -/
theorem card_le (n : ℕ) [Fintype (EMLTable n)] :
    Fintype.card (EMLTable n) ≤ (n + 2) ^ (2 * n + 1) := by
  have hinj : Function.Injective
      (fun T : EMLTable n => (T.operand, T.output)) := by
    rintro ⟨a, ha, o⟩ ⟨b, hb, p⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  have h := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, add_comm n 2,
    ← pow_mul, ← pow_succ] using h

def node : EMLIndex n → OperandNode Unit Unit Unit
  | .inl leaf => if leaf = 0 then .input () else .scalar ()
  | .inr _ => .gate () 2

theorem leaf_arity (i : Fin 2) : (node (Sum.inl i : EMLIndex n)).arity = 0 := by
  by_cases hi : i = 0 <;> simp [node, hi, OperandNode.arity]

/-- Interpret a table as a ranked circuit with a single scalar name, valued at one. -/
def realize : EMLCircuit (EMLIndex n) Unit where
  dag :=
    { rankBound := n + 2
      rank := EMLIndex.rank
      node := node
      operand := fun
        | .inl i => fun p => Fin.elim0 (Fin.cast (leaf_arity i) p)
        | .inr g => T.operand g
      operand_lt := fun
        | .inl i => fun p => Fin.elim0 (Fin.cast (leaf_arity i) p)
        | .inr g => T.earlier g
      outputCount := 1
      output := fun _ => T.output }
  binary := fun v k h => by
    cases v with
    | inl i => by_cases hi : i = 0 <;> simp [node, hi] at h
    | inr g => exact (OperandNode.gate.inj h).2.symm
  singleOutput := rfl

theorem realize_storedGateCount : T.realize.dag.storedGateCount = n := by
  let e : Fin n ≃ T.realize.dag.Gate :=
    { toFun := fun g => ⟨.inr g, rfl⟩
      invFun := fun v => match h : v.val with
        | .inl i => False.elim (by
            have hv := v.property
            change (node v.val).isGate = true at hv
            rw [h] at hv
            by_cases hi : i = 0 <;> simp [node, hi, OperandNode.isGate] at hv)
        | .inr g => g
      left_inv := fun _ => rfl
      right_inv := by
        intro ⟨v, hv⟩
        cases v with
        | inl i =>
          change (node (Sum.inl i : EMLIndex n)).isGate = true at hv
          by_cases hi : i = 0 <;> simp [node, hi, OperandNode.isGate] at hv
        | inr g => rfl }
  rw [OperandDAG.storedGateCount, ← Nat.card_congr e, Nat.card_fin]

theorem realize_eval (x : ℂ) : T.realize.eval (fun _ => 1) x = T.eval x := by
  apply T.realize.eval_eq_of_reachable (T.evalAt x)
  · intro v a _ h
    cases v with
    | inl i =>
      have hi : i = 0 := by
        change node (Sum.inl i : EMLIndex n) = .input a at h
        by_contra hi
        simp [node, hi] at h
      simp [evalAt, hi]
    | inr g => cases h
  · intro v a _ h
    cases v with
    | inl i =>
      have hi : i ≠ 0 := by
        intro hi
        change node (Sum.inl i : EMLIndex n) = .scalar a at h
        simp [node, hi] at h
      simp [evalAt, hi]
    | inr g => cases h
  · intro v k h _
    cases v with
    | inl i =>
      change node (Sum.inl i : EMLIndex n) = .gate () k at h
      by_cases hi : i = 0 <;> simp [node, hi] at h
    | inr g =>
      have hk := T.realize.binary (.inr g) k h
      subst k
      rw [evalAt]
      rfl

end EMLTable

namespace EMLCircuit

variable {V Scalar : Type*} [Fintype V] (C : EMLCircuit V Scalar)

noncomputable def sortKey (g : C.dag.Gate) :
    Fin C.dag.rankBound ×ₗ Fin (Fintype.card V) :=
  toLex (C.dag.rank g.val, Fintype.equivFin V g.val)

theorem sortKey_injective : Function.Injective C.sortKey := by
  intro a b h
  apply Subtype.ext
  exact (Fintype.equivFin V).injective (congrArg (fun k => (ofLex k).2) h)

@[instance_reducible] noncomputable def gateOrder : LinearOrder C.dag.Gate :=
  LinearOrder.lift' C.sortKey C.sortKey_injective

noncomputable def orderedGates :
    letI := C.gateOrder
    C.dag.Gate ≃o Fin C.dag.storedGateCount :=
  letI := C.gateOrder
  (monoEquivOfFin C.dag.Gate
    (show Fintype.card C.dag.Gate = C.dag.storedGateCount from
      Nat.card_eq_fintype_card.symm)).symm

/-- Increasing rank, with a finite vertex enumeration breaking ties. -/
noncomputable def gateIndex : C.dag.Gate ≃ Fin C.dag.storedGateCount :=
  C.orderedGates.toEquiv

private theorem gateIndex_lt {a b : C.dag.Gate} (h : C.dag.rank a.val < C.dag.rank b.val) :
    C.gateIndex a < C.gateIndex b := by
  have hkey : C.sortKey a < C.sortKey b := Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
  let := C.gateOrder
  exact C.orderedGates.strictMono hkey

theorem gateNode (g : C.dag.Gate) : C.dag.node g.val = .gate () 2 := by
  have hg := g.property
  cases h : C.dag.node g.val with
  | input a => simp [h, OperandNode.isGate] at hg
  | scalar a => simp [h, OperandNode.isGate] at hg
  | gate label k =>
    cases label
    congr 1
    exact C.binary _ _ h

noncomputable def encode (v : V) : EMLIndex C.dag.storedGateCount :=
  match h : C.dag.node v with
  | .input _ => .inl 0
  | .scalar _ => .inl 1
  | .gate () _ => .inr (C.gateIndex ⟨v, by simp [h, OperandNode.isGate]⟩)

private theorem encode_input {v : V} {a : Unit} (h : C.dag.node v = .input a) :
    C.encode v = .inl 0 := by
  rw [encode]
  split <;> simp_all

private theorem encode_scalar {v : V} {a : Scalar} (h : C.dag.node v = .scalar a) :
    C.encode v = .inl 1 := by
  rw [encode]
  split <;> simp_all

private theorem encode_gate {v : V} {k : ℕ} (h : C.dag.node v = .gate () k) :
    C.encode v = .inr (C.gateIndex ⟨v, by simp [h, OperandNode.isGate]⟩) := by
  rw [encode]
  split <;> simp_all

def gateOperand (g : C.dag.Gate) (p : Fin 2) : V :=
  C.dag.operand g.val (C.port g.val (C.gateNode g) p)

/-- Store each gate once and collapse duplicate leaves. All stored gates are
retained, including gates outside the output's reachable cone. -/
noncomputable def normalize : EMLTable C.dag.storedGateCount where
  operand g p := C.encode (C.gateOperand (C.gateIndex.symm g) p)
  earlier g p := by
    let v := C.gateIndex.symm g
    let w := C.gateOperand v p
    change (C.encode w).rank < EMLIndex.rank (.inr g)
    have he : C.dag.rank w < C.dag.rank v.val := C.dag.operand_lt v.val _
    cases h : C.dag.node w with
    | input a => rw [C.encode_input h]; exact Nat.lt_of_lt_of_le (by decide : 0 < 2) (by simp [EMLIndex.rank])
    | scalar a => rw [C.encode_scalar h]; exact Nat.lt_of_lt_of_le (by decide : 1 < 2) (by simp [EMLIndex.rank])
    | gate label k =>
      cases label
      rw [C.encode_gate h]
      have hi := C.gateIndex_lt (a := ⟨w, by simp [h, OperandNode.isGate]⟩) (b := v) he
      have hg : C.gateIndex v = g := C.gateIndex.apply_symm_apply g
      rw [hg] at hi
      exact Nat.add_lt_add_right hi 2
  output := C.encode C.output

/-- Normalization preserves both the complex result and failure of principal
evaluation, for every input, with exactly the original stored count. -/
theorem normalize_eval {s : Scalar → ℂ} (hs : ConstantOne s) (x : ℂ) :
    C.normalize.eval x = C.eval s x := by
  symm
  change C.eval s x = C.normalize.evalAt x (C.encode C.output)
  apply C.eval_eq_of_reachable (fun v => C.normalize.evalAt x (C.encode v))
  · intro v a _ h
    rw [C.encode_input h, EMLTable.evalAt]
    rfl
  · intro v a _ h
    rw [C.encode_scalar h, EMLTable.evalAt, hs a]
    rfl
  · intro v k h _
    have hk := C.binary v k h
    subst k
    let g : C.dag.Gate := ⟨v, by simp [h, OperandNode.isGate]⟩
    have hop (p : Fin 2) :
        C.normalize.operand (C.gateIndex g) p = C.encode (C.dag.operand v (C.port v h p)) := by
      change C.encode (C.gateOperand (C.gateIndex.symm (C.gateIndex g)) p) = _
      rw [C.gateIndex.symm_apply_apply g]
      rfl
    rw [C.encode_gate h, EMLTable.evalAt]
    change gate (C.normalize.evalAt x (C.normalize.operand (C.gateIndex g) 0))
      (C.normalize.evalAt x (C.normalize.operand (C.gateIndex g) 1)) = _
    rw [hop, hop]

end EMLCircuit

open EMLCircuit (oneDisk)

/-- Existence at a stored-gate budget, with arbitrary finite vertex types and
scalar names all interpreted as one. -/
def HasBoundedPrincipalEML (s : ℕ) (U : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ (V Scalar : Type) (finite : Fintype V) (C : @EMLCircuit V Scalar finite)
    (a : Scalar → ℂ), C.dag.storedGateCount ≤ s ∧ C.RepresentsConstantOne a U f

theorem HasBoundedPrincipalEML.restrict {s : ℕ} {U W : Set ℂ} {f : ℂ → ℂ}
    (h : HasBoundedPrincipalEML s U f) (hle : W ⊆ U) :
    HasBoundedPrincipalEML s W f := by
  obtain ⟨V, Scalar, finite, C, a, hc, ha, hrep⟩ := h
  exact ⟨V, Scalar, finite, C, a, hc, ha, fun x hx => hrep x (hle hx)⟩

theorem hasBoundedPrincipalEML_iff_table (s : ℕ) (U : Set ℂ) (f : ℂ → ℂ) :
    HasBoundedPrincipalEML s U f ↔
      ∃ T : BoundedEMLTable s, ∀ x ∈ U, T.2.eval x = some (f x) := by
  constructor
  · rintro ⟨V, Scalar, finite, C, a, hc, ha, hrep⟩
    exact ⟨⟨⟨C.dag.storedGateCount, Nat.lt_succ_of_le hc⟩, C.normalize⟩,
      fun x hx => (C.normalize_eval ha x).trans (hrep x hx)⟩
  · rintro ⟨⟨n, T⟩, h⟩
    refine ⟨EMLIndex n.val, Unit, inferInstance, T.realize, fun _ => 1, ?_, fun _ => rfl, ?_⟩
    · rw [T.realize_storedGateCount]
      exact Nat.le_of_lt_succ n.isLt
    · exact fun x hx => (T.realize_eval x).trans (h x hx)

open scoped Classical in
/-- Count the budget-feasible indices in the first N positive exponents.
Any domain containing an evaluation point strictly between zero and one works. -/
noncomputable def boundedPowerIndices (U : Set ℂ) (N s : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n => HasBoundedPrincipalEML s U (fun z => z ^ (2 ^ n : ℕ))

theorem card_boundedPowerIndices_le {U : Set ℂ} {x : ℝ} (hx : 0 < x) (hx₁ : x < 1)
    (hxU : (x : ℂ) ∈ U) (N s : ℕ) :
    (boundedPowerIndices U N s).card ≤ (s + 2) ^ (2 * s + 1) := by
  classical
  let _ := Fintype.ofFinite (EMLTable s)
  have hw (n : ↥(boundedPowerIndices U N s)) :
      ∃ T : EMLTable s, T.eval x = some ((x : ℂ) ^ (2 ^ (n : ℕ) : ℕ)) := by
    have hn := (Finset.mem_filter.mp n.property).2
    obtain ⟨⟨k, T⟩, ht⟩ := (hasBoundedPrincipalEML_iff_table s U _).mp hn
    let hk : k.val ≤ s := Nat.le_of_lt_succ k.isLt
    exact ⟨T.pad hk, (T.pad_eval hk x).trans (ht x hxU)⟩
  have hi : Function.Injective (fun n => (hw n).choose) := by
    intro a b hab
    apply Subtype.ext
    have he := Option.some.inj ((hw a).choose_spec.symm.trans
      ((congrArg (fun T : EMLTable s => T.eval x) hab).trans (hw b).choose_spec))
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow] at he
    have hp := Complex.ofReal_injective he
    rcases lt_trichotomy (a : ℕ) (b : ℕ) with h | h | h
    · exact (pow_lt_pow_right_of_lt_one₀ hx hx₁
        (pow_lt_pow_right₀ (by norm_num : (1 : ℕ) < 2) h)).ne hp.symm |>.elim
    · exact h
    · exact (pow_lt_pow_right_of_lt_one₀ hx hx₁
        (pow_lt_pow_right₀ (by norm_num : (1 : ℕ) < 2) h)).ne hp |>.elim
  calc
    _ = Fintype.card ↥(boundedPowerIndices U N s) := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (EMLTable s) := Fintype.card_le_of_injective _ hi
    _ ≤ _ := EMLTable.card_le s

/-- The same finite bound holds at every positive radius about one,
including the full radius-one disk and every fixed smaller disk. -/
theorem card_boundedPowerIndices_oneDisk_le {r : ℝ} (hr : 0 < r) (N s : ℕ) :
    (boundedPowerIndices (oneDisk r) N s).card ≤ (s + 2) ^ (2 * s + 1) := by
  let d := min (r / 2) (1 / 2)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hdr : d < r := (min_le_left _ _).trans_lt (by linarith)
  have hd₁ : d ≤ 1 / 2 := min_le_right _ _
  refine card_boundedPowerIndices_le (x := 1 - d) (by linarith) (by linarith) ?_ N s
  change ‖((1 - d : ℝ) : ℂ) - 1‖ < r
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    sub_sub_cancel_left, abs_neg, abs_of_pos hd]
  exact hdr

/-- A finite most-index threshold. At most floor(sqrt N) of the first N
indices have budget at most s when the squared syntax bound fits within N. -/
theorem card_boundedPowerIndices_oneDisk_le_sqrt {r : ℝ} (hr : 0 < r) {N s : ℕ}
    (h : ((s + 2) ^ (2 * s + 1)) ^ 2 ≤ N) :
    (boundedPowerIndices (oneDisk r) N s).card ≤ N.sqrt :=
  (card_boundedPowerIndices_oneDisk_le hr N s).trans (Nat.le_sqrt.mpr (by simpa [pow_two] using h))

/-- At least N minus floor(sqrt N) positive indices exceed the threshold.
The conclusion holds for every positive radius, including radius one. -/
theorem most_powerIndices_beyond_budget {r : ℝ} (hr : 0 < r) {N s : ℕ}
    (h : ((s + 2) ^ (2 * s + 1)) ^ 2 ≤ N) :
    N - N.sqrt ≤ ((Finset.Icc 1 N) \ boundedPowerIndices (oneDisk r) N s).card := by
  classical
  have hs : boundedPowerIndices (oneDisk r) N s ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset hs, Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.sub_le_sub_left (card_boundedPowerIndices_oneDisk_le_sqrt hr h) N

/-- A fixed stored budget on every smaller concentric disk is equivalent to
the same budget on the full open disk, for any fixed observable. -/
theorem hasBoundedPrincipalEML_oneDisk_iff (s : ℕ) (f : ℂ → ℂ) :
    HasBoundedPrincipalEML s (oneDisk 1) f ↔
      ∀ r : ℝ, 0 < r → r < 1 → HasBoundedPrincipalEML s (oneDisk r) f := by
  constructor
  · intro h r _ hr
    exact h.restrict (fun x hx => lt_trans hx hr)
  · intro h
    rw [hasBoundedPrincipalEML_iff_table]
    by_contra! hn
    classical
    let : Fintype (BoundedEMLTable s) := Fintype.ofFinite _
    -- A finite set of counterexamples can all be placed in one smaller disk.
    have common (S : Finset (BoundedEMLTable s)) :
        ∃ r : ℝ, 0 < r ∧ r < 1 ∧
          ∀ T ∈ S, ∃ x ∈ oneDisk r, T.2.eval x ≠ some (f x) := by
      induction S using Finset.induction_on with
      | empty => exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
      | @insert T S _ ih =>
        obtain ⟨r, hr0, hr1, hS⟩ := ih
        obtain ⟨x, hx, hTx⟩ := hn T
        change ‖x - 1‖ < 1 at hx
        obtain ⟨q, hq, hq1⟩ := exists_between (max_lt hr1 hx)
        refine ⟨q, hr0.trans ((le_max_left _ _).trans_lt hq), hq1, ?_⟩
        intro A hA
        rcases Finset.mem_insert.mp hA with rfl | hA
        · exact ⟨x, (le_max_right _ _).trans_lt hq, hTx⟩
        · obtain ⟨y, hy, hAy⟩ := hS A hA
          exact ⟨y, lt_trans hy ((le_max_left _ _).trans_lt hq), hAy⟩
    obtain ⟨r, hr0, hr1, hbad⟩ := common Finset.univ
    obtain ⟨T, hT⟩ := (hasBoundedPrincipalEML_iff_table s _ f).mp (h r hr0 hr1)
    obtain ⟨x, hx, hne⟩ := hbad T (Finset.mem_univ T)
    exact hne (hT x hx)


/-- The fixed stored budget viewed through the witness class of finite tables. -/
noncomputable def principalTableClass : WitnessClass ℂ ℂ where
  Template := Σ n : ℕ, EMLTable n
  cost := Sigma.fst
  realizes T U f := ∀ x ∈ U, T.2.eval x = some (f x)
  restrict hUV h x hx := h x (hUV hx)
  congr he h x hx := (h x hx).trans (congrArg some (he hx))

theorem principalTableClass_within_iff (s : ℕ) (U : Set ℂ) (f : ℂ → ℂ) :
    principalTableClass.Within U f s ↔ HasBoundedPrincipalEML s U f := by
  rw [hasBoundedPrincipalEML_iff_table]
  constructor
  · rintro ⟨⟨n, T⟩, hT, hn⟩
    exact ⟨⟨⟨n, Nat.lt_succ_of_le hn⟩, T⟩, hT⟩
  · rintro ⟨⟨n, T⟩, hT⟩
    exact ⟨⟨n.val, T⟩, hT, Nat.le_of_lt_succ n.isLt⟩

section Controls

private def leafTable (leaf : Fin 2) : EMLTable 0 where
  operand g := Fin.elim0 g
  earlier g := Fin.elim0 g
  output := .inl leaf

-- Either leaf can be the output at budget zero.
example : HasBoundedPrincipalEML 0 Set.univ id := by
  apply (hasBoundedPrincipalEML_iff_table _ _ _).mpr
  refine ⟨⟨0, leafTable 0⟩, fun x _ => ?_⟩
  change (leafTable 0).evalAt x (.inl 0) = some x
  simp [EMLTable.evalAt]

example : HasBoundedPrincipalEML 0 Set.univ (fun _ => 1) := by
  apply (hasBoundedPrincipalEML_iff_table _ _ _).mpr
  refine ⟨⟨0, leafTable 1⟩, fun x _ => ?_⟩
  change (leafTable 1).evalAt x (.inl 1) = some 1
  rw [EMLTable.evalAt]
  rfl

private def unusedRepeatedGate : EMLTable 1 where
  operand _ _ := .inl 0
  earlier g _ := by
    change 0 < g.val + 2
    omega
  output := .inl 1

-- Both ports use the coordinate. The unused log at zero is undefined,
-- while the realized circuit and its normalization still return one.
example :
    unusedRepeatedGate.evalAt 0 (.inr 0) = none ∧
    unusedRepeatedGate.realize.normalize.eval 0 = some 1 := by
  constructor
  · rw [EMLTable.evalAt]
    simp [unusedRepeatedGate, EMLTable.evalAt, EMLCircuit.gate]
  · rw [unusedRepeatedGate.realize.normalize_eval (s := fun _ => 1) (fun _ => rfl),
      unusedRepeatedGate.realize_eval]
    change unusedRepeatedGate.evalAt 0 (.inl 1) = some 1
    rw [EMLTable.evalAt]
    rfl

end Controls
end Incidence
