module

public import Incidence.PrincipalEMLDiskPower
public import Incidence.PrincipalEMLBinaryScale

@[expose] public section

namespace Incidence.EMLCircuit

open Complex

noncomputable section

private def coordinateCircuit : EMLCircuit Unit Unit where
  dag :=
    { rankBound := 1
      rank := fun _ => 0
      node := fun _ => .input ()
      operand := fun _ _ => ()
      operand_lt := by intro v i; exact Fin.elim0 i
      outputCount := 1
      output := fun _ => () }
  binary := by simp
  singleOutput := rfl

private theorem disk_bounds {r : ℝ} (hr : r < 1) {z : ℂ} (hz : z ∈ oneDisk r) :
    0 < z.re ∧ 1 - r < ‖z‖ := by
  change ‖z - 1‖ < r at hz
  have hre := (abs_le.mp (abs_re_le_norm (z - 1))).1
  rw [sub_re, one_re] at hre
  have hnorm := re_le_norm z
  constructor <;> linarith

private theorem logDiskConstruction (r : ℝ) (hr : r < 1)
    (k n : Nat) (hshift : 0 < ((k : ℝ) + 2) + Real.log (1 - r)) :
    ∃ (V : Type) (finite : Fintype V) (C : @EMLCircuit V Unit finite),
      C.RepresentsConstantOne scalarOne (oneDisk r) (fun z => z ^ (2 ^ n : Nat)) ∧
        C.dag.storedGateCount = 75 + 4 * (k + 1 - 2) + binaryLogCost n := by
  let U := oneDisk r
  let bank := positiveIntegers (k + 1)
  let C := withCoordinate bank.circuit
  let a : ScaleInputs C scalarOne U :=
    ⟨.inl (bank.integer 0), .inl bank.zero, .inl bank.logTwo, .inl bank.logThree,
      withCoordinate_wire (fun x _ => bank.one_eval x),
      withCoordinate_wire (fun x _ => bank.zero_eval x),
      withCoordinate_wire (fun x _ => bank.logTwo_eval x),
      withCoordinate_wire (fun x _ => bank.logThree_eval x)⟩
  let shift : ℝ := (k : ℝ) + 2
  let w := bank.integer (Fin.last (k + 1))
  let two := bank.integer (⟨1, by omega⟩ : Fin (k + 1 + 1))
  have hw : C.WireValue scalarOne U (.inl w) (fun _ => (shift : ℂ)) := by
    apply withCoordinate_wire
    intro x _
    simpa [w, shift, Nat.cast_add, add_assoc, one_add_one_eq_two] using bank.integer_eval (Fin.last (k + 1)) x
  have htwo : C.WireValue scalarOne U (.inl two) (fun _ => 2) := by
    apply withCoordinate_wire
    intro x _
    simpa [two, one_add_one_eq_two] using bank.integer_eval (⟨1, by omega⟩ : Fin (k + 1 + 1)) x
  have hin : C.WireValue scalarOne U (.inr ()) id := fun x _ =>
    C.evalAt_input (show C.dag.node (.inr ()) = .input () from rfl)
  let d := binaryRestoration a n
  let b := d.constants
  let L := logFragment (d.input (.inr ())) b.one
  let D := L.extend d.circuit
  let j := L.scaleInclusion d.circuit
  have hlog : D.WireValue scalarOne U (.inr 2) log :=
    log_represents d.circuit scalarOne U _ _ id
      (fun z hz => ⟨d.inclusion.wire hin z hz, mem_slitPlane_iff.mpr (Or.inl (disk_bounds hr hz).1)⟩)
      b.one_value
  have hstrip (z : ℂ) (hz : z ∈ U) : |(log z).im| < Real.pi := by
    rw [log_im]
    exact (abs_arg_lt_pi_div_two_iff.mpr (Or.inl (disk_bounds hr hz).1)).trans
      (by linarith [Real.pi_pos])
  let left : d.Vertex ⊕ Fin 3 := Sum.inl (d.input (.inl w))
  let t : d.Vertex ⊕ Fin 3 := Sum.inl (d.input (.inl two))
  let o : d.Vertex ⊕ Fin 3 := Sum.inl b.one
  let zero : d.Vertex ⊕ Fin 3 := Sum.inl b.zero
  let l : d.Vertex ⊕ Fin 3 := Sum.inl b.logThree
  let A := shiftedAddition D left (.inr 2) t zero l o
  let i := additionInclusion D left (.inr 2) t zero l o
  have hA : A.Represents scalarOne U (fun z => (shift : ℂ) + log z) :=
    shiftedAddition_represents D scalarOne U _ _ _ _ _ _ _ _
      (j.wire (d.inclusion.wire hw)) hlog (j.wire (d.inclusion.wire htwo))
      (j.wire b.zero_value) (j.wire b.logThree_value) (j.wire b.one_value)
      (fun _ _ => ⟨by rw [ofReal_re]; dsimp [shift]; linarith [Nat.cast_nonneg (α := ℝ) k], real_strip shift⟩) hstrip
      (fun z hz => by simpa [add_im] using hstrip z hz)
  have hpos (z : ℂ) (hz : z ∈ U) : 0 < ((shift : ℂ) + log z).re := by
    rw [add_re, ofReal_re, log_re]
    have hl := Real.log_le_log (sub_pos.mpr hr) (disk_bounds hr hz).2.le
    linarith [show 0 < shift + Real.log (1 - r) from hshift]
  let ji := j.trans i
  let P := positiveScaling A A.output (additionEmbedding (.inl d.leftLog))
    (additionEmbedding (.inl d.rightLog)) (additionEmbedding o)
  let p := positiveScalingInclusion A A.output (additionEmbedding (.inl d.leftLog))
    (additionEmbedding (.inl d.rightLog)) (additionEmbedding o)
  let c : ℝ := 2 ^ n
  have hc : 0 < c := d.positive.1
  have hP : P.Represents scalarOne U (fun z => (c : ℂ) * ((shift : ℂ) + log z)) :=
    positiveScaling_represents A scalarOne U _ _ _ _ _ hc d.positive.2.1
      d.positive.2.2 d.shift hA hpos (ji.wire d.left_value) (ji.wire d.right_value)
      (ji.wire b.one_value)
  let all := ji.trans p
  let e (v : d.Vertex) := positiveScalingEmbedding (additionEmbedding (Sum.inl v : d.Vertex ⊕ Fin 3))
  let Q := positiveScaling P (e (d.input (.inl w))) (e d.leftLog) (e d.rightLog) (e b.one)
  let q := positiveScalingInclusion P (e (d.input (.inl w))) (e d.leftLog) (e d.rightLog) (e b.one)
  have hQ : Q.Represents scalarOne U (fun _ => (c : ℂ) * (shift : ℂ)) :=
    positiveScaling_represents P scalarOne U _ _ _ _ _ hc d.positive.2.1
      d.positive.2.2 d.shift (all.wire (d.inclusion.wire hw))
      (fun _ _ => by rw [ofReal_re]; dsimp [shift]; positivity) (all.wire d.left_value)
      (all.wire d.right_value) (all.wire b.one_value)
  let oq := positiveScalingEmbedding (e b.one)
  let T := subtractionCircuit Q (positiveScalingEmbedding P.output) Q.output oq
  let ti := subtractionInclusion Q (positiveScalingEmbedding P.output) Q.output oq
  have ho := (all.trans q).wire b.one_value
  have hT : T.Represents scalarOne U (fun z => (c : ℂ) * log z) := by
    intro z hz
    have hs := subtraction_represents Q scalarOne U _ _ _ _ _
      (fun y hy => ⟨q.wire hP y hy, by rw [re_ofReal_mul]; exact mul_pos hc (hpos y hy)⟩)
      (fun y hy => ⟨hQ y hy, by simpa only [← ofReal_mul] using real_strip (c * shift)⟩)
      ho z hz
    exact hs.trans (congrArg some (by ring))
  let E := exponentialFragment T.output (.inl (.inl oq))
  refine ⟨_, inferInstance, E.extend T, ⟨scalarOne_constantOne, ?_⟩, ?_⟩
  · intro z hz
    have he := exponential_represents T scalarOne U _ _ _ hT (ti.wire ho) z hz
    have hcast : (c : ℂ) = ↑(2 ^ n : Nat) := by simp [c]
    have hz0 : z ≠ 0 := by
      intro h
      simpa [h] using (disk_bounds hr hz).1
    have heq : exp ((c : ℂ) * log z) = z ^ (2 ^ n : Nat) := by
      rw [hcast, exp_nat_mul, exp_log hz0]
    exact he.trans (congrArg some heq)
  · rw [Fragment.storedGateCount_extend, subtraction_stored, positiveScaling_stored,
      positiveScaling_stored, shiftedAddition_stored, Fragment.storedGateCount_extend,
      d.stored, withCoordinate_stored, bank.stored]
    omega

/-- A single circuit per radius and exponent, with a radius-independent logarithmic coefficient. -/
theorem exists_diskPower_log_upper :
    ∃ B : Nat, ∀ r : ℝ, 0 < r → r < 1 → ∃ A : Nat, ∀ n : Nat,
      ∃ (V : Type) (finite : Fintype V) (C : @EMLCircuit V Unit finite),
        C.RepresentsConstantOne scalarOne (oneDisk r) (fun z => z ^ (2 ^ n : Nat)) ∧
          C.dag.storedGateCount ≤ A + B * (1 + Nat.log 2 (n + 1)) := by
  refine ⟨44, fun r _ hr => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (-Real.log (1 - r))
  refine ⟨101 + 4 * (k + 1 - 2), fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    refine ⟨Unit, inferInstance, coordinateCircuit, ⟨scalarOne_constantOne, ?_⟩, ?_⟩
    · intro z _
      simpa [EMLCircuit.eval] using coordinateCircuit.evalAt_input
        (s := scalarOne) (x := z) (show coordinateCircuit.dag.node () = .input () from rfl)
    · have hzero : coordinateCircuit.dag.storedGateCount = 0 := by
        let _ : IsEmpty coordinateCircuit.dag.Gate := ⟨by rintro ⟨v, m, h⟩⟩
        simp [OperandDAG.storedGateCount]
      omega
  · obtain ⟨V, finite, C, hC, hcost⟩ := logDiskConstruction r hr k n (by linarith)
    have hlog := Nat.log_mono_right (b := 2) (show n ≤ n + 1 by omega)
    exact ⟨V, finite, C, hC, by rw [hcost]; have hb := binaryLogCost_le n; omega⟩

-- Specialize to a disk near radius one with a nonzero low bit.
example :
    ∃ (V : Type) (finite : Fintype V) (C : @EMLCircuit V Unit finite),
      C.RepresentsConstantOne scalarOne (oneDisk (99 / 100)) (fun z => z ^ (512 : Nat)) := by
  obtain ⟨B, hB⟩ := exists_diskPower_log_upper
  obtain ⟨A, hA⟩ := hB (99 / 100) (by norm_num) (by norm_num)
  obtain ⟨V, finite, C, hC, _⟩ := hA 9
  exact ⟨V, finite, C, hC⟩

private theorem disk_one_bounds {z : ℂ} (hz : z ∈ oneDisk 1) :
    z ≠ 0 ∧ 0 < z.re ∧ ‖z‖ < 2 := by
  change ‖z - 1‖ < 1 at hz
  have hre := (abs_le.mp (abs_re_le_norm (z - 1))).1
  rw [sub_re, one_re] at hre
  have hpos : 0 < z.re := by linarith
  refine ⟨fun h => by simp [h] at hpos, hpos, ?_⟩
  calc
    ‖z‖ = ‖z - 1 + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ < 2 := by rw [norm_one]; linarith

/-- Uniform stored-gate bound for inverse powers on the whole open radius-one disk. -/
theorem exists_diskInversePower_log_upper (n : Nat) :
    ∃ (V : Type) (finite : Fintype V) (C : @EMLCircuit V Unit finite),
      C.RepresentsConstantOne scalarOne (oneDisk 1) (fun z => (z ^ (2 ^ n : Nat))⁻¹) ∧
        C.dag.storedGateCount ≤ 40 + 44 * (1 + Nat.log 2 (n + 1)) := by
  let U := oneDisk 1
  let bank := positiveIntegers 1
  let C := withCoordinate bank.circuit
  let a : ScaleInputs C scalarOne U :=
    ⟨.inl (bank.integer 0), .inl bank.zero, .inl bank.logTwo, .inl bank.logThree,
      withCoordinate_wire (fun x _ => bank.one_eval x),
      withCoordinate_wire (fun x _ => bank.zero_eval x),
      withCoordinate_wire (fun x _ => bank.logTwo_eval x),
      withCoordinate_wire (fun x _ => bank.logThree_eval x)⟩
  have hin : C.WireValue scalarOne U (.inr ()) id := fun x _ =>
    C.evalAt_input (show C.dag.node (.inr ()) = .input () from rfl)
  let d := binaryRestoration a n
  let b := d.constants
  let L := logFragment (d.input (.inr ())) b.one
  let D := L.extend d.circuit
  let j := L.scaleInclusion d.circuit
  have hlog : D.WireValue scalarOne U (.inr 2) log :=
    log_represents d.circuit scalarOne U _ _ id
      (fun z hz => ⟨d.inclusion.wire hin z hz,
        mem_slitPlane_iff.mpr (Or.inl (disk_one_bounds hz).2.1)⟩)
      b.one_value
  have hstrip (z : ℂ) (hz : z ∈ U) : |(log z).im| < Real.pi := by
    rw [log_im]
    exact (abs_arg_lt_pi_div_two_iff.mpr (Or.inl (disk_one_bounds hz).2.1)).trans
      (by linarith [Real.pi_pos])
  let o : d.Vertex ⊕ Fin 3 := Sum.inl b.one
  let A := subtractionCircuit D o (.inr 2) o
  let i := subtractionInclusion D o (.inr 2) o
  have hA : A.Represents scalarOne U (fun z => 1 - log z) :=
    subtraction_represents D scalarOne U _ _ _ _ _
      (fun z hz => ⟨j.wire b.one_value z hz, by simp⟩)
      (fun z hz => ⟨hlog z hz, hstrip z hz⟩) (j.wire b.one_value)
  have hpos (z : ℂ) (hz : z ∈ U) : 0 < (1 - log z).re := by
    rw [sub_re, one_re, log_re]
    have h := disk_one_bounds hz
    linarith [Real.log_le_sub_one_of_pos (norm_pos_iff.mpr h.1), h.2.2]
  let ji := j.trans i
  let shiftedWire (v : d.Vertex) : ((d.Vertex ⊕ Fin 3) ⊕ Fin 3) ⊕ Fin 2 :=
    .inl (.inl (.inl v))
  let P := positiveScaling A A.output (shiftedWire d.leftLog)
    (shiftedWire d.rightLog) (shiftedWire b.one)
  let p := positiveScalingInclusion A A.output (shiftedWire d.leftLog)
    (shiftedWire d.rightLog) (shiftedWire b.one)
  let c : ℝ := 2 ^ n
  have hc : 0 < c := d.positive.1
  have hP : P.Represents scalarOne U (fun z => (c : ℂ) * (1 - log z)) :=
    positiveScaling_represents A scalarOne U _ _ _ _ _ hc d.positive.2.1
      d.positive.2.2 d.shift hA hpos (ji.wire d.left_value) (ji.wire d.right_value)
      (ji.wire b.one_value)
  let all := ji.trans p
  let e (v : d.Vertex) := positiveScalingEmbedding (shiftedWire v)
  let Q := positiveScaling P (e b.one) (e d.leftLog) (e d.rightLog) (e b.one)
  let q := positiveScalingInclusion P (e b.one) (e d.leftLog) (e d.rightLog) (e b.one)
  have hQ : Q.Represents scalarOne U (fun _ => (c : ℂ) * 1) :=
    positiveScaling_represents P scalarOne U _ _ _ _ _ hc d.positive.2.1
      d.positive.2.2 d.shift (all.wire b.one_value)
      (fun _ _ => by simp) (all.wire d.left_value)
      (all.wire d.right_value) (all.wire b.one_value)
  let oq := positiveScalingEmbedding (e b.one)
  let T := subtractionCircuit Q (positiveScalingEmbedding P.output) Q.output oq
  let ti := subtractionInclusion Q (positiveScalingEmbedding P.output) Q.output oq
  have ho := (all.trans q).wire b.one_value
  have hT : T.Represents scalarOne U (fun z => -((c : ℂ) * log z)) := by
    intro z hz
    have hs := subtraction_represents Q scalarOne U _ _ _ _ _
      (fun y hy => ⟨q.wire hP y hy, by rw [re_ofReal_mul]; exact mul_pos hc (hpos y hy)⟩)
      (fun y hy => ⟨hQ y hy, by simpa using real_strip c⟩)
      ho z hz
    exact hs.trans (congrArg some (by ring))
  let E := exponentialFragment T.output (.inl (.inl oq))
  refine ⟨_, inferInstance, E.extend T, ⟨scalarOne_constantOne, ?_⟩, ?_⟩
  · intro z hz
    have he := exponential_represents T scalarOne U _ _ _ hT (ti.wire ho) z hz
    have hcast : (c : ℂ) = ↑(2 ^ n : Nat) := by simp [c]
    have heq : exp (-((c : ℂ) * log z)) = (z ^ (2 ^ n : Nat))⁻¹ := by
      rw [exp_neg, hcast, exp_nat_mul, exp_log (disk_one_bounds hz).1]
    exact he.trans (congrArg some heq)
  · rw [Fragment.storedGateCount_extend, subtraction_stored, positiveScaling_stored,
      positiveScaling_stored, subtraction_stored, Fragment.storedGateCount_extend,
      d.stored, withCoordinate_stored, bank.stored]
    have hb := binaryLogCost_le n
    have hlog := Nat.log_mono_right (b := 2) (show n ≤ n + 1 by omega)
    omega

example :
    ∃ (V : Type) (finite : Fintype V) (C : @EMLCircuit V Unit finite),
      C.RepresentsConstantOne scalarOne (oneDisk 1) (fun z => z⁻¹) ∧
        C.dag.storedGateCount ≤ 84 := by
  simpa using exists_diskInversePower_log_upper 0

example :
    ∃ (V : Type) (finite : Fintype V) (C : @EMLCircuit V Unit finite),
      C.RepresentsConstantOne scalarOne (oneDisk 1) (fun z => (z ^ 2)⁻¹) ∧
        C.dag.storedGateCount ≤ 128 := by
  simpa [show Nat.log 2 2 = 1 by decide] using exists_diskInversePower_log_upper 1

example :
    ∃ (V : Type) (finite : Fintype V) (C : @EMLCircuit V Unit finite),
      C.RepresentsConstantOne scalarOne (oneDisk 1) (fun z => (z ^ 512)⁻¹) ∧
        C.dag.storedGateCount ≤ 216 := by
  simpa [show Nat.log 2 10 = 3 by decide] using exists_diskInversePower_log_upper 9

end

end Incidence.EMLCircuit
