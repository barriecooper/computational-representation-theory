module

public import Incidence.PrincipalEMLScaleData

@[expose] public section

namespace Incidence.EMLCircuit

open Complex

noncomputable section

variable {V : Type} [Fintype V]

/-- Add a coordinate leaf to a stored graph without adding or replacing any gates. -/
def withCoordinate (C : EMLCircuit V Unit) : EMLCircuit (V ⊕ Unit) Unit where
  dag :=
    { rankBound := C.dag.rankBound + 1
      rank := Sum.elim (fun v => Fin.castLE (Nat.le_add_right _ _) (C.dag.rank v)) (fun _ => ⟨0, by omega⟩)
      node := Sum.elim C.dag.node (fun _ => .input ())
      operand := fun v => match v with
        | .inl w => fun i => .inl (C.dag.operand w i)
        | .inr _ => Fin.elim0
      operand_lt := by
        intro v i
        cases v with
        | inl w => exact C.dag.operand_lt w i
        | inr _ => exact Fin.elim0 i
      outputCount := 1
      output := fun _ => .inr () }
  binary := by
    intro v n h
    cases v with
    | inl w => exact C.binary w n h
    | inr _ => cases h
  singleOutput := rfl

theorem withCoordinate_stored (C : EMLCircuit V Unit) :
    (withCoordinate C).dag.storedGateCount = C.dag.storedGateCount := by
  let e : (withCoordinate C).dag.Gate ≃ C.dag.Gate :=
    { toFun := fun ⟨v, h⟩ => match v with
        | .inl w => ⟨w, h⟩
        | .inr _ => False.elim (by cases h)
      invFun := fun ⟨w, h⟩ => ⟨.inl w, h⟩
      left_inv := by rintro ⟨v, h⟩; cases v with
                    | inl _ => rfl
                    | inr _ => cases h
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

theorem withCoordinate_evalAt_old (C : EMLCircuit V Unit) (s : Unit → ℂ) (x : ℂ)
    (v : V) : (withCoordinate C).evalAt s (.inl v) x = C.evalAt s v x := by
  cases h : C.dag.node v with
  | input a => rw [(withCoordinate C).evalAt_input (v := .inl v) h, C.evalAt_input h]
  | scalar a => rw [(withCoordinate C).evalAt_scalar (v := .inl v) h, C.evalAt_scalar h]
  | gate label m =>
    cases label
    rw [(withCoordinate C).evalAt_gate (v := .inl v) h, C.evalAt_gate h]
    change gate ((withCoordinate C).evalAt s (.inl (C.dag.operand v (C.port v h 0))) x)
      ((withCoordinate C).evalAt s (.inl (C.dag.operand v (C.port v h 1))) x) = _
    rw [withCoordinate_evalAt_old C s x _, withCoordinate_evalAt_old C s x _]
termination_by (C.dag.rank v).val
decreasing_by all_goals exact C.dag.operand_lt v _

theorem withCoordinate_wire {C : EMLCircuit V Unit} {U : Set ℂ} {v : V} {A : ℂ → ℂ}
    (h : C.WireValue scalarOne U v A) :
    (withCoordinate C).WireValue scalarOne U (.inl v) A :=
  fun x hx => (withCoordinate_evalAt_old C scalarOne x v).trans (h x hx)

theorem subtractionInclusion (C : EMLCircuit V Unit) (a b o : V) :
    ScaleInclusion C (subtractionCircuit C a b o)
      (Function.Embedding.inl.trans Function.Embedding.inl) :=
  (Fragment.scaleInclusion _ C).trans (Fragment.scaleInclusion _ _)

def positiveScalingEmbedding : V ↪ ((V ⊕ Fin 3) ⊕ Fin 4) ⊕ Fin 1 :=
  (Function.Embedding.inl.trans Function.Embedding.inl).trans Function.Embedding.inl

theorem positiveScalingInclusion (C : EMLCircuit V Unit) (a l r o : V) :
    ScaleInclusion C (positiveScaling C a l r o)
      positiveScalingEmbedding :=
  ((Fragment.scaleInclusion _ C).trans (Fragment.scaleInclusion _ _)).trans
    (Fragment.scaleInclusion _ _)

def smallMultiplicationInclusion (C : EMLCircuit V Unit) (u v t z l m o : V) :
    { f // ScaleInclusion C (smallMultiplication C u v t z l m o) f } := by
  let B := multiplicationBase C u v t z l m o
  let original w : AdditionVertices V ⊕ Fin 4 := .inl (additionInput w)
  let L₁ := shiftedLog B (original u) (original z) (original l) (original o)
  let L := multiplicationLogs B (original u) (original v)
    (original z) (original l) (original o)
  let A := shiftedAddition L (.inl (.inl (.inr 2))) (.inr 2)
    (logsInput (original t)) (logsInput (original z)) (logsInput (original m))
    (logsInput (original o))
  let one := additionInput (logsInput (original o))
  let F := exponentialFragment (.inr 3) one
  have hB := (additionInclusion C u v t z m o).trans
    ((shiftFragment (.inr 3) (additionInput z) (additionInput l)
      (additionInput o)).scaleInclusion (shiftedAddition C u v t z m o))
  have hL := (shiftedLogInclusion B (original u) (original z) (original l) (original o)).trans
    (shiftedLogInclusion L₁ (shiftedLogEmbedding (original v))
      (shiftedLogEmbedding (original z)) (shiftedLogEmbedding (original l))
      (shiftedLogEmbedding (original o)))
  have hA := additionInclusion L (.inl (.inl (.inr 2))) (.inr 2)
    (logsInput (original t)) (logsInput (original z)) (logsInput (original m))
    (logsInput (original o))
  have h := hB.trans (hL.trans (hA.trans ((F.scaleInclusion A).trans
    (subtractionInclusion (F.extend A) (.inr 0)
      (.inl (additionInput (logsInput (.inr 3)))) (.inl one)))))
  exact ⟨_, h⟩

/-- A shared sequence of squarings above a supplied small wire. -/
structure SquaringStage (C : EMLCircuit V Unit) (U : Set ℂ) (A : ℂ → ℂ) (n : Nat) where
  Vertex : Type
  finite : Fintype Vertex
  circuit : @EMLCircuit Vertex Unit finite
  embed : V ↪ Vertex
  inclusion : ScaleInclusion C circuit embed
  stored : circuit.dag.storedGateCount = C.dag.storedGateCount + 68 * n
  wire : Vertex
  value : circuit.WireValue scalarOne U wire (fun x => A x ^ (2 ^ n : Nat))
  small : ∀ x ∈ U, ‖A x ^ (2 ^ n : Nat)‖ < 1 / 2

attribute [instance] SquaringStage.finite

def squareSmall (C : EMLCircuit V Unit) {U : Set ℂ} {A : ℂ → ℂ} {w t : V}
    (a : ScaleInputs C scalarOne U) (ht : C.WireValue scalarOne U t (fun _ => 2))
    (hw : C.WireValue scalarOne U w A) (hA : ∀ x ∈ U, ‖A x‖ < 1 / 2) :
    (n : Nat) → SquaringStage C U A n
  | 0 => ⟨V, inferInstance, C, _, ScaleInclusion.refl C, by simp, w, by simpa only [pow_zero, pow_one], by simpa only [pow_zero, pow_one]⟩
  | n + 1 => by
      let d := squareSmall C a ht hw hA n
      let b := a.lift d.inclusion
      let D := smallMultiplication d.circuit d.wire d.wire (d.embed t)
        b.zero b.logTwo b.logThree b.one
      let inc := smallMultiplicationInclusion d.circuit d.wire d.wire (d.embed t)
        b.zero b.logTwo b.logThree b.one
      have hpow (x : ℂ) : A x ^ (2 ^ (n + 1) : Nat) =
          A x ^ (2 ^ n : Nat) * A x ^ (2 ^ n : Nat) := by
        rw [pow_succ (2 : Nat), pow_mul, pow_two]
      refine ⟨_, inferInstance, D, _, d.inclusion.trans inc.property, ?_,
        D.output, ?_, ?_⟩
      · rw [smallMultiplication_stored, d.stored, Nat.mul_succ, Nat.add_assoc]
      · intro x hx
        change D.evalAt scalarOne D.output x = some (A x ^ (2 ^ (n + 1) : Nat))
        rw [hpow]
        exact smallMultiplication_represents d.circuit scalarOne U _ _ _ _ _ _ _ _ _
          d.value d.value (d.inclusion.wire ht) b.zero_value b.logTwo_value b.logThree_value
          b.one_value d.small d.small x hx
      · intro x hx
        rw [hpow, norm_mul]
        have h := d.small x hx
        nlinarith [mul_nonneg (norm_nonneg (A x ^ (2 ^ n : Nat))) (sub_nonneg.mpr h.le)]


/-- Open disks about one in the complex plane. -/
def oneDisk (r : ℝ) : Set ℂ := {z | ‖z - 1‖ < r}

theorem disk_im {r : ℝ} (hr : r ≤ Real.pi) {z : ℂ} (hz : z ∈ oneDisk r) :
    |z.im| < Real.pi := by
  have h : |z.im| ≤ ‖z - 1‖ := by simpa using abs_im_le_norm (z - 1)
  exact (h.trans_lt hz).trans_le hr

theorem disk_shift_re {r : ℝ} (hr : r ≤ Real.pi) {z : ℂ} (hz : z ∈ oneDisk r) :
    0 < (z + 5).re := by
  have h : |z.re - 1| ≤ ‖z - 1‖ := by simpa using abs_re_le_norm (z - 1)
  have hz' : ‖z - 1‖ < r := hz
  rw [add_re]
  norm_num
  linarith [neg_abs_le (z.re - 1), Real.pi_le_four]

theorem disk_small {r : ℝ} (hr : r ≤ Real.pi) {z : ℂ} (hz : z ∈ oneDisk r) :
    ‖z / 11‖ < 1 / 2 := by
  have h := norm_add_le (z - 1) (1 : ℂ)
  rw [sub_add_cancel, norm_one] at h
  have hz' : ‖z - 1‖ < r := hz
  rw [norm_div]
  norm_num
  linarith [Real.pi_le_four]

/-- The normalized coordinate and the original scale log share one integer bank. -/
structure DiskNormalization (r : ℝ) where
  Vertex : Type
  finite : Fintype Vertex
  circuit : @EMLCircuit Vertex Unit finite
  stored : circuit.dag.storedGateCount = 101
  constants : ScaleInputs circuit scalarOne (oneDisk r)
  two : Vertex
  two_value : circuit.WireValue scalarOne (oneDisk r) two (fun _ => 2)
  logarithm : Vertex
  log_value : circuit.WireValue scalarOne (oneDisk r) logarithm
    (fun _ => (Real.log 11 : ℂ))
  value : circuit.Represents scalarOne (oneDisk r) (fun z => z / 11)

attribute [instance] DiskNormalization.finite

/-- Shift by five, scale by 1/11, and subtract a synthesized 5/11. -/
def diskNormalization (r : ℝ) (hr : r ≤ Real.pi) : DiskNormalization r := by
  let U := oneDisk r
  let bank := positiveIntegers 10
  let C := withCoordinate bank.circuit
  let a : ScaleInputs C scalarOne U :=
    ⟨.inl (bank.integer 0), .inl bank.zero, .inl bank.logTwo, .inl bank.logThree,
      withCoordinate_wire (fun x _ => bank.one_eval x),
      withCoordinate_wire (fun x _ => bank.zero_eval x),
      withCoordinate_wire (fun x _ => bank.logTwo_eval x),
      withCoordinate_wire (fun x _ => bank.logThree_eval x)⟩
  have hin : C.WireValue scalarOne U (.inr ()) id := fun x _ =>
    C.evalAt_input (show C.dag.node (.inr ()) = .input () from rfl)
  have hint (i : Fin 11) :
      C.WireValue scalarOne U (.inl (bank.integer i)) (fun _ => (i.val : ℂ) + 1) :=
    withCoordinate_wire (fun x _ => bank.integer_eval i x)
  have hB : C.WireValue scalarOne U (.inl (bank.integer 10)) (fun _ => ((11 : ℝ) : ℂ)) := by
    have h := hint 10
    norm_num at h ⊢
    exact h
  let seed := scaleSeed a (.inl (bank.integer 10)) (B := 11) (by norm_num) hB
  let seedOnSelf : ScaleStage seed.circuit scalarOne U (Real.log 11) 0 :=
    ⟨_, inferInstance, seed.circuit, _, ScaleInclusion.refl _, by simp, seed.constants,
      seed.two, seed.two_value, seed.logarithm, seed.log_value, seed.nonneg⟩
  let d := seedOnSelf.normalize
  let D := d.circuit
  let b := d.constants
  have hscale : Real.exp (-(Real.log 11)) = (11 : ℝ)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
  have hdiv (z : ℂ) : ((Real.exp (-(Real.log 11)) : ℝ) : ℂ) * z = z / 11 := by
    rw [hscale, ofReal_inv, ofReal_ofNat, mul_comm, ← div_eq_mul_inv]
  have h5 : D.WireValue scalarOne U (d.input (seed.input (.inl (bank.integer 4)))) (fun _ => 5) := by
    have h := d.inclusion.wire (seed.inclusion.wire (hint 4))
    norm_num at h
    exact h
  have h6 : D.WireValue scalarOne U (d.input (seed.input (.inl (bank.integer 5)))) (fun _ => 6) := by
    have h := d.inclusion.wire (seed.inclusion.wire (hint 5))
    norm_num at h
    exact h
  let Q := positiveScaling D (d.input (seed.input (.inl (bank.integer 4)))) d.leftLog d.rightLog b.one
  let q := positiveScalingInclusion D (d.input (seed.input (.inl (bank.integer 4)))) d.leftLog d.rightLog b.one
  have hQ : Q.WireValue scalarOne U Q.output (fun _ => (5 : ℂ) / 11) := by
    intro x hx
    have h := positiveScaling_represents D scalarOne U _ _ _ _ _ d.positive.1
      d.positive.2.1 d.positive.2.2 d.shift h5 (fun _ _ => by norm_num)
      d.left_value d.right_value b.one_value x hx
    change Q.evalAt scalarOne Q.output x = some (((Real.exp (-(Real.log 11)) : ℝ) : ℂ) * 5) at h
    exact h.trans (congrArg some (hdiv 5))
  let f := positiveScalingEmbedding (V := d.Vertex)
  let L := logFragment (f (d.input (seed.input (.inl (bank.integer 5))))) (f b.one)
  let l := L.scaleInclusion Q
  have hL : (L.extend Q).WireValue scalarOne U (.inr 2) (fun _ => log 6) :=
    log_represents Q scalarOne U _ _ _ (fun x hx =>
      ⟨q.wire h6 x hx, mem_slitPlane_iff.mpr (Or.inl (by norm_num))⟩) (q.wire b.one_value)
  let k := q.trans l
  let g := f.trans (Function.Embedding.inl : _ ↪ _ ⊕ Fin 3)
  let F := shiftFragment (g (d.input (seed.input (.inr ())))) (g b.zero) (.inr 2) (g b.one)
  let P := F.extend (L.extend Q)
  have hP : P.WireValue scalarOne U P.output (fun x => x + 5) := by
    intro x hx
    have h := shift_represents (L.extend Q) scalarOne U (g (d.input (seed.input (.inr ()))))
      (g b.zero) (.inr 2) (g b.one) id
      (a := 1) (b := 6) (by norm_num) (by norm_num)
      (fun x hx => ⟨k.wire (d.inclusion.wire (seed.inclusion.wire hin)) x hx, disk_im hr hx⟩)
      (fun y hy => by rw [ofReal_one, log_one]; exact k.wire b.zero_value y hy) hL (k.wire b.one_value) x hx
    change P.evalAt scalarOne P.output x = some (x + ((6 - 1 : ℝ) : ℂ)) at h
    simpa only [show (6 : ℝ) - 1 = 5 by norm_num, ofReal_ofNat] using h
  let p := k.trans (F.scaleInclusion (L.extend Q))
  let j := g.trans (Function.Embedding.inl : _ ↪ _ ⊕ Fin 4)
  let R := positiveScaling P P.output (j d.leftLog) (j d.rightLog) (j b.one)
  let ri := positiveScalingInclusion P P.output (j d.leftLog) (j d.rightLog) (j b.one)
  have hR : R.WireValue scalarOne U R.output (fun x => (x + 5) / 11) := by
    have h := positiveScaling_represents P scalarOne U _ _ _ _ _ d.positive.1
      d.positive.2.1 d.positive.2.2 d.shift hP (fun _ hx => disk_shift_re hr hx)
      (p.wire d.left_value) (p.wire d.right_value) (p.wire b.one_value)
    intro x hx
    have he := h x hx
    change R.evalAt scalarOne R.output x = some (((Real.exp (-(Real.log 11)) : ℝ) : ℂ) * (x + 5)) at he
    exact he.trans (congrArg some (hdiv (x + 5)))
  let qi := ((l.trans (F.scaleInclusion (L.extend Q))).trans ri)
  let quotientEmbedding := ((Function.Embedding.inl :
    (((d.Vertex ⊕ Fin 3) ⊕ Fin 4) ⊕ Fin 1) ↪ _ ⊕ Fin 3).trans
    (Function.Embedding.inl : _ ↪ _ ⊕ Fin 4)).trans positiveScalingEmbedding
  let RQ := quotientEmbedding Q.output
  let ro := p.trans ri
  let e := j.trans (positiveScalingEmbedding (V := _))
  let G := subtractionCircuit R R.output RQ (e b.one)
  let gi := subtractionInclusion R R.output RQ (e b.one)
  have hG : G.Represents scalarOne U (fun x => x / 11) := by
    intro x hx
    have h := subtraction_represents R scalarOne U _ _ _ _ _
      (fun y hy => ⟨hR y hy, by
        rw [div_eq_mul_inv, mul_comm, ← ofReal_ofNat (n := 11), ← ofReal_inv, re_ofReal_mul]
        exact mul_pos (by norm_num) (disk_shift_re hr hy)⟩)
      (fun y hy => ⟨qi.wire hQ y hy, by norm_num [div_im, Real.pi_pos]⟩)
      (ro.wire b.one_value) x hx
    have he : (x + 5) / 11 - (5 : ℂ) / 11 = x / 11 := by
      rw [← sub_div, add_sub_cancel_right]
    exact h.trans (congrArg some he)
  let all := ro.trans gi
  -- Retain the original log seed and the two wire for restoration.
  let si := d.inclusion.trans all
  exact ⟨_, inferInstance, G, by
    rw [subtraction_stored, positiveScaling_stored, Fragment.storedGateCount_extend,
      Fragment.storedGateCount_extend, positiveScaling_stored, d.stored, seed.stored,
      withCoordinate_stored, bank.stored],
    b.lift all, _, si.wire seed.two_value, _, si.wire seed.log_value, hG⟩

/-- A finite circuit with its uniform specification and exact stored gate count. -/
structure DiskPower (r : ℝ) (n : Nat) where
  Vertex : Type
  finite : Fintype Vertex
  circuit : @EMLCircuit Vertex Unit finite
  represents : circuit.RepresentsConstantOne scalarOne (oneDisk r) (fun z => z ^ (2 ^ n : Nat))
  stored : circuit.dag.storedGateCount = 90 * n + 126

attribute [instance] DiskPower.finite

/-- Normalize once, square the same wire at each stage, then restore the scale. -/
def diskPower (r : ℝ) (hr : r ≤ Real.pi) (n : Nat) : DiskPower r n := by
  let a := diskNormalization r hr
  let d := squareSmall a.circuit a.constants a.two_value a.value (fun _ hx => disk_small hr hx) n
  let seed : ScaleStage d.circuit scalarOne (oneDisk r) (Real.log 11) 0 :=
    ⟨_, inferInstance, d.circuit, _, ScaleInclusion.refl _, by simp,
      a.constants.lift d.inclusion, d.embed a.two, d.inclusion.wire a.two_value,
      d.embed a.logarithm, d.inclusion.wire a.log_value, Real.log_nonneg (by norm_num)⟩
  let restore := (seed.iterate n).restore
  let b := restore.constants
  let G := smallScaling restore.circuit (restore.input d.wire) b.zero b.logTwo
    restore.leftLog restore.rightLog restore.circuit.output b.one
  have hscale : Real.exp ((2 : ℝ)^n * Real.log 11) = (11 : ℝ) ^ (2 ^ n : Nat) := by
    have hcast : ((↑(2 ^ n : Nat)) : ℝ) = (2 : ℝ)^n := by norm_cast
    rw [← hcast, ← Real.log_pow, Real.exp_log (pow_pos (by norm_num) _)]
  refine ⟨_, inferInstance, G, ⟨scalarOne_constantOne, ?_⟩, ?_⟩
  · intro x hx
    have h := restore.scaleSmallInput d.value d.small x hx
    change G.eval scalarOne x =
      some ((Real.exp ((2 : ℝ)^n * Real.log 11) : ℝ) * (x / 11) ^ (2 ^ n : Nat)) at h
    have he : ((Real.exp ((2 : ℝ)^n * Real.log 11) : ℝ) : ℂ) *
        (x / 11) ^ (2 ^ n : Nat) = x ^ (2 ^ n : Nat) := by
      rw [hscale, ofReal_pow, ofReal_ofNat, div_pow, mul_comm,
        div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num : (11 : ℂ) ≠ 0))]
    exact h.trans (congrArg some he)
  · rw [smallScaling_stored, restore.stored, d.stored, a.stored]
    omega

/-- The linear upper bound is uniform in the input and holds even for n = 0. -/
theorem exists_diskPower_upper (r : ℝ) (_hr : 0 < r) (hπ : r ≤ Real.pi) :
    ∃ a b : Nat, ∀ n : Nat, ∃ (V : Type) (finite : Fintype V)
      (C : @EMLCircuit V Unit finite),
      C.RepresentsConstantOne scalarOne (oneDisk r) (fun z => z ^ (2 ^ n : Nat)) ∧
        C.dag.storedGateCount ≤ a * n + b := by
  refine ⟨90, 126, fun n => ?_⟩
  let d := diskPower r hπ n
  exact ⟨d.Vertex, d.finite, d.circuit, d.represents, d.stored.le⟩

end

end Incidence.EMLCircuit
