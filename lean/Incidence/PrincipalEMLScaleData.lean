module

public import Incidence.PrincipalEMLScalars

@[expose] public section

namespace Incidence.EMLCircuit

open Complex

noncomputable section

variable {V W X S : Type} [Fintype V] [Fintype W] [Fintype X]

/-- The inclusion of stored vertices preserves node labels, ordered operands and partial
evaluation, even for vertices outside the current output cone. -/
structure ScaleInclusion (C : EMLCircuit V S) (D : EMLCircuit W S) (f : V ↪ W) : Prop where
  node : ∀ v, D.dag.node (f v) = C.dag.node v
  operand : ∀ v (i : Fin (C.dag.node v).arity),
    D.dag.operand (f v) (Fin.cast (congrArg OperandNode.arity (node v).symm) i) =
      f (C.dag.operand v i)
  eval : ∀ s x v, D.evalAt s (f v) x = C.evalAt s v x
  noInput : (∀ v, C.dag.node v ≠ .input ()) → ∀ w, D.dag.node w ≠ .input ()

theorem ScaleInclusion.refl (C : EMLCircuit V S) :
    ScaleInclusion C C (Function.Embedding.refl V) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, id⟩

theorem ScaleInclusion.trans {C : EMLCircuit V S} {D : EMLCircuit W S}
    {E : EMLCircuit X S} {f : V ↪ W} {g : W ↪ X}
    (h : ScaleInclusion C D f) (j : ScaleInclusion D E g) :
    ScaleInclusion C E (f.trans g) := by
  refine ⟨fun v => (j.node (f v)).trans (h.node v), ?_, ?_, j.noInput ∘ h.noInput⟩
  · intro v i
    change E.dag.operand (g (f v)) _ = g (f (C.dag.operand v i))
    rw [← h.operand v i, ← j.operand]
    congr 1
  · intro s x v
    exact (j.eval s x (f v)).trans (h.eval s x v)

theorem Fragment.scaleInclusion {n : Nat} (F : Fragment V n) (C : EMLCircuit V S) :
    ScaleInclusion C (F.extend C) Function.Embedding.inl := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, F.evalAt_old C, ?_⟩
  intro h v hv
  cases v with
  | inl v => exact h v hv
  | inr j => cases hv

theorem ScaleInclusion.wire {C : EMLCircuit V S} {D : EMLCircuit W S} {f : V ↪ W}
    (h : ScaleInclusion C D f) {s : S → ℂ} {U : Set ℂ} {w : V} {A : ℂ → ℂ}
    (hw : C.WireValue s U w A) : D.WireValue s U (f w) A :=
  fun x hx => (h.eval s x w).trans (hw x hx)

def additionEmbedding : V ↪ AdditionVertices V :=
  ⟨additionInput, by intro a b h; simpa [additionInput] using h⟩

theorem additionInclusion (C : EMLCircuit V S) (u v two z three o : V) :
    ScaleInclusion C (shiftedAddition C u v two z three o) additionEmbedding := by
  unfold shiftedAddition shiftedSubtraction zeroSubtractionCircuit subtractionCircuit
  exact ((((((Fragment.scaleInclusion _ C).trans (Fragment.scaleInclusion _ _)).trans
    (Fragment.scaleInclusion _ _)).trans (Fragment.scaleInclusion _ _)).trans (Fragment.scaleInclusion _ _)).trans
    (Fragment.scaleInclusion _ _)).trans (Fragment.scaleInclusion _ _)

def negationEmbedding : V ↪ ((V ⊕ Fin 3) ⊕ Fin 2) ⊕ Fin 4 :=
  (Function.Embedding.inl.trans Function.Embedding.inl).trans Function.Embedding.inl

theorem negationInclusion (C : EMLCircuit V S) (t w l z o : V) :
    ScaleInclusion C (zeroSubtractionCircuit C t w l z o) negationEmbedding := by
  unfold zeroSubtractionCircuit subtractionCircuit
  exact ((Fragment.scaleInclusion _ C).trans (Fragment.scaleInclusion _ _)).trans (Fragment.scaleInclusion _ _)

theorem real_slit {r : ℝ} (h : 0 < r) : (r : ℂ) ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (by simpa using h))

theorem real_strip (r : ℝ) : |(r : ℂ).im| < Real.pi := by
  simp [Real.pi_pos]

/-- The original constant producers are shared by every subsequent fragment. -/
structure ScaleInputs (C : EMLCircuit V S) (s : S → ℂ) (U : Set ℂ) where
  one : V
  zero : V
  logTwo : V
  logThree : V
  one_value : C.WireValue s U one (fun _ => 1)
  zero_value : C.WireValue s U zero (fun _ => 0)
  logTwo_value : C.WireValue s U logTwo (fun _ => log 2)
  logThree_value : C.WireValue s U logThree (fun _ => log 3)

def ScaleInputs.lift {C : EMLCircuit V S} {D : EMLCircuit W S} {f : V ↪ W}
    {s : S → ℂ} {U : Set ℂ} (a : ScaleInputs C s U) (h : ScaleInclusion C D f) :
    ScaleInputs D s U :=
  ⟨f a.one, f a.zero, f a.logTwo, f a.logThree,
    h.wire a.one_value, h.wire a.zero_value, h.wire a.logTwo_value, h.wire a.logThree_value⟩

/-- A shared real log wire and the constant wires needed at the next doubling. -/
structure ScaleStage (C : EMLCircuit V S) (s : S → ℂ) (U : Set ℂ) (t : ℝ) (n : Nat) where
  Vertex : Type
  finite : Fintype Vertex
  circuit : @EMLCircuit Vertex S finite
  input : V ↪ Vertex
  inclusion : ScaleInclusion C circuit input
  stored : circuit.dag.storedGateCount = C.dag.storedGateCount + n
  constants : ScaleInputs circuit s U
  two : Vertex
  two_value : circuit.WireValue s U two (fun _ => 2)
  logarithm : Vertex
  log_value : circuit.WireValue s U logarithm (fun _ => (t : ℂ))
  nonneg : 0 ≤ t

attribute [instance] ScaleStage.finite

variable {C : EMLCircuit V S} {s : S → ℂ} {U : Set ℂ}

/-- Compute Log B once, and derive the shared two wire from the supplied Log 2. -/
def scaleSeed (a : ScaleInputs C s U) (b : V) {B : ℝ} (hB : 1 ≤ B)
    (hb : C.WireValue s U b (fun _ => (B : ℂ))) :
    ScaleStage C s U (Real.log B) 4 := by
  let L := logFragment b a.one
  let E := exponentialFragment (V := V ⊕ Fin 3) (.inl a.logTwo) (.inl a.one)
  let hL := L.scaleInclusion C
  let hE := E.scaleInclusion (L.extend C)
  have hpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hl := log_represents C s U b a.one (fun _ => (B : ℂ))
    (fun x hx => ⟨hb x hx, real_slit hpos⟩) a.one_value
  have ht := exponential_represents (L.extend C) s U _ _ _
    (hL.wire a.logTwo_value) (hL.wire a.one_value)
  refine ⟨_, inferInstance, E.extend (L.extend C), _, hL.trans hE, ?_,
    a.lift (hL.trans hE), .inr 0, ?_, .inl (.inr 2), ?_, Real.log_nonneg hB⟩
  · rw [Fragment.storedGateCount_extend, Fragment.storedGateCount_extend]
  · intro x hx
    have hv := ht x hx
    change (E.extend (L.extend C)).evalAt s (.inr 0) x = _ at hv
    simpa [exp_log (show (2 : ℂ) ≠ 0 by norm_num)] using hv
  · apply hE.wire
    intro x hx
    have hv := hl x hx
    change (L.extend C).evalAt s (.inr 2) x = _ at hv
    simpa [← ofReal_log hpos.le] using hv

/-- Append one shifted addition. Both operands select the same stored wire. -/
def ScaleStage.double {t : ℝ} {n : Nat} (d : ScaleStage C s U t n) :
    ScaleStage C s U (2 * t) (n + 22) := by
  let a := d.constants
  let D := shiftedAddition d.circuit d.logarithm d.logarithm d.two a.zero a.logThree a.one
  let h := additionInclusion d.circuit d.logarithm d.logarithm d.two a.zero a.logThree a.one
  refine ⟨_, inferInstance, D, _, d.inclusion.trans h, ?_, a.lift h, _,
    h.wire d.two_value, .inr 3, ?_, mul_nonneg (by norm_num) d.nonneg⟩
  · rw [shiftedAddition_stored, d.stored, Nat.add_assoc]
  · have hv := shiftedAddition_represents d.circuit s U _ _ _ _ _ _ _ _
      d.log_value d.log_value d.two_value a.zero_value a.logThree_value a.one_value
      (fun _ _ => ⟨by simpa using (show -2 < t by linarith [d.nonneg]), real_strip t⟩)
      (fun _ _ => real_strip t)
      (fun _ _ => by rw [← ofReal_add]; exact real_strip (t + t))
    intro x hx
    have he := hv x hx
    change D.evalAt s (.inr 3) x = _ at he
    simpa [ofReal_mul, two_mul] using he

/-- After k doublings the accumulated cost is exact, including for k = 0. -/
def ScaleStage.iterate {t : ℝ} {n : Nat} (d : ScaleStage C s U t n) :
    (k : Nat) → ScaleStage C s U ((2 : ℝ)^k * t) (n + 22 * k)
  | 0 => by simpa using d
  | k + 1 => by
      have e : 2 * ((2 : ℝ)^k * t) = (2 : ℝ)^(k + 1) * t := by rw [pow_succ]; ring
      simpa only [e, Nat.mul_succ, Nat.add_assoc] using (d.iterate k).double

/-- Scale and shift data in one extended graph. The output is the scale itself. -/
structure ScaleData (C : EMLCircuit V S) (s : S → ℂ) (U : Set ℂ)
    (c p q : ℝ) (n : Nat) where
  Vertex : Type
  finite : Fintype Vertex
  circuit : @EMLCircuit Vertex S finite
  input : V ↪ Vertex
  inclusion : ScaleInclusion C circuit input
  stored : circuit.dag.storedGateCount = C.dag.storedGateCount + n
  constants : ScaleInputs circuit s U
  left : Vertex
  right : Vertex
  left_parameter : circuit.WireValue s U left (fun _ => (p : ℂ))
  right_parameter : circuit.WireValue s U right (fun _ => (q : ℂ))
  leftLog : Vertex
  rightLog : Vertex
  left_value : circuit.WireValue s U leftLog (fun _ => log (p : ℂ))
  right_value : circuit.WireValue s U rightLog (fun _ => log (q : ℂ))
  scale_value : circuit.Represents s U (fun _ => (c : ℂ))
  positive : 0 < c ∧ 0 < p ∧ 0 < q
  shift : q - p = Real.log c

attribute [instance] ScaleData.finite

theorem ScaleData.scaleInput {c p q : ℝ} {n : Nat} (d : ScaleData C s U c p q n)
    {w : V} {A : ℂ → ℂ} (hw : C.WireValue s U w A) (hA : ∀ x ∈ U, 0 < (A x).re) :
    (positiveScaling d.circuit (d.input w) d.leftLog d.rightLog d.constants.one).Represents
      s U (fun x => (c : ℂ) * A x) :=
  positiveScaling_represents _ s U _ _ _ _ A d.positive.1 d.positive.2.1
    d.positive.2.2 d.shift (d.inclusion.wire hw) hA d.left_value d.right_value
    d.constants.one_value

/-- The scale output can itself be used as an operand of subsequent fragments. -/
theorem ScaleData.scaleWire {c p q : ℝ} {n : Nat} (d : ScaleData C s U c p q n) :
    d.circuit.WireValue s U d.circuit.output (fun _ => (c : ℂ)) :=
  d.scale_value

theorem ScaleData.scaleSmallInput {c p q : ℝ} {n : Nat} (d : ScaleData C s U c p q n)
    {w : V} {A : ℂ → ℂ} (hw : C.WireValue s U w A) (hA : ∀ x ∈ U, ‖A x‖ < 1 / 2) :
    (smallScaling d.circuit (d.input w) d.constants.zero d.constants.logTwo
      d.leftLog d.rightLog d.circuit.output d.constants.one).Represents
      s U (fun x => (c : ℂ) * A x) :=
  smallScaling_represents _ s U _ _ _ _ _ _ _ A d.positive.1 d.positive.2.1
    d.positive.2.2 d.shift (d.inclusion.wire hw) hA d.constants.zero_value
    d.constants.logTwo_value d.left_value d.right_value d.scaleWire d.constants.one_value

def shiftedLogEmbedding : V ↪ (V ⊕ Fin 4) ⊕ Fin 3 :=
  Function.Embedding.inl.trans Function.Embedding.inl

theorem shiftedLogInclusion (C : EMLCircuit V S) (w z l o : V) :
    ScaleInclusion C (shiftedLog C w z l o) shiftedLogEmbedding :=
  (Fragment.scaleInclusion _ C).trans (Fragment.scaleInclusion _ _)

theorem scaleShiftValues (a : ScaleInputs C s U) {w : V} {t : ℝ} (ht : 0 ≤ t)
    (hw : C.WireValue s U w (fun _ => (t : ℂ))) :
    let D := shiftedLog C w a.zero a.logTwo a.one
    D.WireValue s U (.inl (.inr 3)) (fun _ => ((1 + t : ℝ) : ℂ)) ∧
      D.WireValue s U (.inr 2) (fun _ => log ((1 + t : ℝ) : ℂ)) := by
  let F := shiftFragment w a.zero a.logTwo a.one
  have hshift : (F.extend C).WireValue s U (.inr 3) (fun _ => ((1 + t : ℝ) : ℂ)) := by
    have h := shift_represents C s U w a.zero a.logTwo a.one (fun _ => (t : ℂ))
      (a := 1) (b := 2) zero_lt_one (by norm_num)
      (fun x hx => ⟨hw x hx, real_strip t⟩)
      (by simpa [WireValue] using a.zero_value)
      (by simpa [WireValue] using a.logTwo_value) a.one_value
    intro x hx
    have hv := h x hx
    change (F.extend C).evalAt s (.inr 3) x = _ at hv
    norm_num [ofReal_add, add_comm] at hv ⊢
    exact hv
  let L := logFragment (V := V ⊕ Fin 4) (.inr 3) (.inl a.one)
  exact ⟨(L.scaleInclusion _).wire hshift,
    log_represents (F.extend C) s U _ _ _
      (fun x hx => ⟨hshift x hx, real_slit (by linarith)⟩)
      ((F.scaleInclusion C).wire a.one_value)⟩

/-- Restore the scale from the nonnegative real log wire. -/
def ScaleStage.restore {t : ℝ} {n : Nat} (d : ScaleStage C s U t n) :
    ScaleData C s U (Real.exp t) 1 (1 + t) (n + 8) := by
  let a := d.constants
  let D := shiftedLog d.circuit d.logarithm a.zero a.logTwo a.one
  let h := shiftedLogInclusion d.circuit d.logarithm a.zero a.logTwo a.one
  let E := exponentialFragment (shiftedLogEmbedding d.logarithm) (shiftedLogEmbedding a.one)
  let j := h.trans (E.scaleInclusion D)
  have hv := scaleShiftValues a d.nonneg d.log_value
  refine ⟨_, inferInstance, E.extend D, _, d.inclusion.trans j, ?_, a.lift j,
    (shiftedLogEmbedding.trans Function.Embedding.inl) a.one, .inl (.inl (.inr 3)), j.wire a.one_value, (E.scaleInclusion D).wire hv.1,
    (shiftedLogEmbedding.trans Function.Embedding.inl) a.zero, .inl (.inr 2), ?_, (E.scaleInclusion D).wire hv.2, ?_,
    ⟨Real.exp_pos _, zero_lt_one, by linarith [d.nonneg]⟩, ?_⟩
  · unfold E D shiftedLog
    rw [Fragment.storedGateCount_extend, Fragment.storedGateCount_extend,
      Fragment.storedGateCount_extend, d.stored]
    omega
  · simpa using j.wire a.zero_value
  · simpa only [ofReal_exp] using exponential_represents D s U _ _ _
      (h.wire d.log_value) (h.wire a.one_value)
  · rw [Real.log_exp]
    ring

/-- Normalize by the reciprocal, sharing the original logarithm in the shift data
and in the negation followed by one exponential. -/
def ScaleStage.normalize {t : ℝ} {n : Nat} (d : ScaleStage C s U t n) :
    ScaleData C s U (Real.exp (-t)) (1 + t) 1 (n + 17) := by
  let a := d.constants
  let D := shiftedLog d.circuit d.logarithm a.zero a.logTwo a.one
  let h := shiftedLogInclusion d.circuit d.logarithm a.zero a.logTwo a.one
  let b := a.lift h
  let N := zeroSubtractionCircuit D (shiftedLogEmbedding d.two)
    (shiftedLogEmbedding d.logarithm) b.logThree b.zero b.one
  let j := negationInclusion D (shiftedLogEmbedding d.two)
    (shiftedLogEmbedding d.logarithm) b.logThree b.zero b.one
  let E := exponentialFragment (V := ((((d.Vertex ⊕ Fin 4) ⊕ Fin 3) ⊕ Fin 3) ⊕ Fin 2) ⊕ Fin 4)
    (.inr 3) (negationEmbedding b.one)
  let r := j.trans (E.scaleInclusion N)
  let inclusion := h.trans r
  have hv := scaleShiftValues a d.nonneg d.log_value
  have hneg : N.WireValue s U (.inr 3) (fun _ => - (t : ℂ)) :=
    zeroSubtraction_represents D s U (shiftedLogEmbedding d.two)
      (shiftedLogEmbedding d.logarithm) b.logThree b.zero b.one (fun _ => (t : ℂ))
      (r := 2) (by norm_num)
      (by simpa [WireValue] using h.wire d.two_value)
      (fun x hx => ⟨h.wire d.log_value x hx, real_strip t⟩)
      (by norm_num; exact b.logThree_value) b.zero_value b.one_value
  refine ⟨_, inferInstance, E.extend N, _, d.inclusion.trans inclusion, ?_, a.lift inclusion,
    (negationEmbedding.trans Function.Embedding.inl) (.inl (.inr 3)),
    (shiftedLogEmbedding.trans (negationEmbedding.trans Function.Embedding.inl)) a.one,
    r.wire hv.1, inclusion.wire a.one_value,
    (negationEmbedding.trans Function.Embedding.inl) (.inr 2),
    (shiftedLogEmbedding.trans (negationEmbedding.trans Function.Embedding.inl)) a.zero,
    r.wire hv.2, ?_, ?_,
    ⟨Real.exp_pos _, by linarith [d.nonneg], zero_lt_one⟩, ?_⟩
  · unfold E N
    rw [Fragment.storedGateCount_extend, zeroSubtraction_stored]
    unfold D shiftedLog
    rw [Fragment.storedGateCount_extend, Fragment.storedGateCount_extend, d.stored]
    omega
  · simpa using inclusion.wire a.zero_value
  · simpa only [ofReal_exp, ofReal_neg] using
      exponential_represents N s U _ _ _ hneg (j.wire b.one_value)
  · rw [Real.log_exp]
    ring

/-- Restoration above supplied wires. The one-time setup adds four gates, each
doubling adds 22, and the final scale and shift data add eight. -/
def restoration (a : ScaleInputs C s U) (b : V) {B : ℝ} (hB : 1 ≤ B)
    (hb : C.WireValue s U b (fun _ => (B : ℂ))) (k : Nat) :
    ScaleData C s U (B ^ (2 ^ k : Nat)) 1 (1 + (2 : ℝ)^k * Real.log B)
      (12 + 22 * k) := by
  have h : Real.exp ((2 : ℝ)^k * Real.log B) = B ^ (2 ^ k : Nat) := by
    have hcast : ((↑(2 ^ k : Nat)) : ℝ) = (2 : ℝ)^k := by norm_cast
    rw [← hcast, ← Real.log_pow, Real.exp_log (pow_pos (by linarith) _)]
  have hcost : 4 + 22 * k + 8 = 12 + 22 * k := by omega
  simpa only [h, hcost] using ((scaleSeed a b hB hb).iterate k).restore

/-- Normalization above supplied wires, with a fixed total of 21 added gates. -/
def normalization (a : ScaleInputs C s U) (b : V) {B : ℝ} (hB : 1 ≤ B)
    (hb : C.WireValue s U b (fun _ => (B : ℂ))) :
    ScaleData C s U B⁻¹ (1 + Real.log B) 1 21 := by
  simpa only [Real.exp_neg, Real.exp_log (show 0 < B by linarith)] using
    (scaleSeed a b hB hb).normalize

namespace IntegerBank

def scaleInputs {n : Nat} (bank : IntegerBank n) :
    ScaleInputs bank.circuit scalarOne Set.univ :=
  ⟨bank.integer 0, bank.zero, bank.logTwo, bank.logThree,
    fun x _ => bank.one_eval x, fun x _ => bank.zero_eval x,
    fun x _ => bank.logTwo_eval x, fun x _ => bank.logThree_eval x⟩

theorem last_value {n : Nat} (bank : IntegerBank n) :
    bank.circuit.WireValue scalarOne Set.univ (bank.integer (Fin.last n))
      (fun _ => ((↑n + 1 : ℝ) : ℂ)) := by
  intro x _
  simpa using bank.integer_eval (Fin.last n) x

theorem base_ge_one (n : Nat) : (1 : ℝ) ≤ ↑n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]

end IntegerBank

/-- Closed restoration for the base n+1 from one shared integer bank. -/
def integerRestoration (n k : Nat) :
    ScaleData (positiveIntegers n).circuit scalarOne Set.univ
      ((↑n + 1 : ℝ) ^ (2 ^ k : Nat)) 1 (1 + (2 : ℝ)^k * Real.log (↑n + 1))
      (12 + 22 * k) :=
  let bank := positiveIntegers n
  restoration bank.scaleInputs (bank.integer (Fin.last n)) (IntegerBank.base_ge_one n)
    bank.last_value k

/-- Closed normalization for the base n+1 from one shared integer bank. -/
def integerNormalization (n : Nat) :
    ScaleData (positiveIntegers n).circuit scalarOne Set.univ
      (↑n + 1 : ℝ)⁻¹ (1 + Real.log (↑n + 1)) 1 21 :=
  let bank := positiveIntegers n
  normalization bank.scaleInputs (bank.integer (Fin.last n)) (IntegerBank.base_ge_one n)
    bank.last_value

theorem integerRestoration_closed (n k : Nat) :
    (integerRestoration n k).circuit.Closed :=
  (integerRestoration n k).inclusion.noInput (positiveIntegers n).closed

theorem integerNormalization_closed (n : Nat) :
    (integerNormalization n).circuit.Closed :=
  (integerNormalization n).inclusion.noInput (positiveIntegers n).closed

theorem integerRestoration_stored (n k : Nat) :
    (integerRestoration n k).circuit.dag.storedGateCount = 32 + 4 * (n - 2) + 22 * k := by
  rw [(integerRestoration n k).stored, (positiveIntegers n).stored]
  omega

theorem integerNormalization_stored (n : Nat) :
    (integerNormalization n).circuit.dag.storedGateCount = 41 + 4 * (n - 2) := by
  rw [(integerNormalization n).stored, (positiveIntegers n).stored]
  omega

end

end Incidence.EMLCircuit
