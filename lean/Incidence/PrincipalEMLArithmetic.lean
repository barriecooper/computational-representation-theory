module

public import Incidence.PrincipalEMLFragments

@[expose] public section

namespace Incidence.EMLCircuit

open Complex

variable {V Scalar : Type*} [Fintype V]

/-- Evaluation of a supplied wire on the whole domain with one fixed valuation. -/
def WireValue (C : EMLCircuit V Scalar) (s : Scalar → ℂ) (U : Set ℂ)
    (w : V) (W : ℂ → ℂ) : Prop :=
  ∀ x ∈ U, C.evalAt s w x = some (W x)

private theorem value_old {n : Nat} (F : Fragment V n)
    {C : EMLCircuit V Scalar} {s : Scalar → ℂ} {U : Set ℂ} {w : V} {W : ℂ → ℂ}
    (h : C.WireValue s U w W) : (F.extend C).WireValue s U (Sum.inl w) W :=
  fun x hx => (F.evalAt_old C s x w).trans (h x hx)

private theorem small_re {z : ℂ} (h : ‖z‖ < 1 / 2) : -(1 / 2) < z.re :=
  (abs_lt.mp ((abs_re_le_norm z).trans_lt h)).1

private theorem small_im {z : ℂ} (h : ‖z‖ < 1 / 2) : |z.im| < 1 / 2 :=
  (abs_im_le_norm z).trans_lt h

/-- Shift by two, subtract, and shift down by two using the original scalar wires. -/
def shiftedSubtraction (C : EMLCircuit V Scalar) (u v zero logThree one : V) :=
  (shiftFragment (V := ((V ⊕ Fin 4) ⊕ Fin 3) ⊕ Fin 2) (.inr 1)
    (Sum.inl (Sum.inl (Sum.inl logThree))) (Sum.inl (Sum.inl (Sum.inl zero)))
    (Sum.inl (Sum.inl (Sum.inl one)))).extend
    (subtractionCircuit ((shiftFragment u zero logThree one).extend C)
      (.inr 3) (Sum.inl v) (Sum.inl one))

theorem shiftedSubtraction_stored (C : EMLCircuit V Scalar) (u v z l o : V) :
    (shiftedSubtraction C u v z l o).dag.storedGateCount = C.dag.storedGateCount + 13 := by
  unfold shiftedSubtraction
  rw [Fragment.storedGateCount_extend, subtraction_stored, Fragment.storedGateCount_extend]

theorem shiftedSubtraction_represents
    (C : EMLCircuit V Scalar) (s : Scalar → ℂ) (U : Set ℂ)
    (u v z l o : V) (A B : ℂ → ℂ)
    (hu : C.WireValue s U u A) (hv : C.WireValue s U v B)
    (hz : C.WireValue s U z (fun _ => 0))
    (hl : C.WireValue s U l (fun _ => log 3))
    (ho : C.WireValue s U o (fun _ => 1))
    (hA : ∀ x ∈ U, -2 < (A x).re ∧ |(A x).im| < Real.pi)
    (hB : ∀ x ∈ U, |(B x).im| < Real.pi)
    (hAB : ∀ x ∈ U, |(A x - B x).im| < Real.pi) :
    (shiftedSubtraction C u v z l o).Represents s U (fun x => A x - B x) := by
  let F := shiftFragment u z l o
  have hup : (F.extend C).WireValue s U (.inr 3) (fun x => A x + 2) := by
    have h := shift_represents C s U u z l o A (a := 1) (b := 3)
      (by norm_num) (by norm_num) (fun x hx => ⟨hu x hx, (hA x hx).2⟩)
      (by simpa [WireValue] using hz) (by simpa [WireValue] using hl) ho
    intro x hx
    have he := h x hx
    change (F.extend C).evalAt s (.inr 3) x = some (A x + ((3 - 1 : ℝ) : ℂ)) at he
    norm_num at he ⊢
    exact he
  have hsub : (subtractionCircuit (F.extend C) (.inr 3) (Sum.inl v) (Sum.inl o)).WireValue
      s U (.inr 1) (fun x => A x + 2 - B x) :=
    subtraction_represents (F.extend C) s U (.inr 3) (Sum.inl v) (Sum.inl o) (fun x => A x + 2) B
      (fun x hx => ⟨hup x hx, by simp; linarith [(hA x hx).1]⟩)
      (fun x hx => ⟨value_old F hv x hx, hB x hx⟩) (value_old F ho)
  have hdown := shift_represents
    (subtractionCircuit (F.extend C) (.inr 3) (Sum.inl v) (Sum.inl o)) s U
    (.inr 1) (Sum.inl (Sum.inl (Sum.inl l))) (Sum.inl (Sum.inl (Sum.inl z))) (Sum.inl (Sum.inl (Sum.inl o)))
    (fun x => A x + 2 - B x) (a := 3) (b := 1) (by norm_num) (by norm_num)
    (fun x hx => ⟨hsub x hx, by simpa [sub_im, add_im] using hAB x hx⟩)
    (fun x hx => by simpa [subtractionCircuit, F] using hl x hx)
    (fun x hx => by simpa [subtractionCircuit, F] using hz x hx)
    (fun x hx => by simpa [subtractionCircuit, F] using ho x hx)
  intro x hx
  have he : A x + 2 - B x + ((1 - 3 : ℝ) : ℂ) = A x - B x := by push_cast; ring
  simpa only [shiftedSubtraction, F, he] using hdown x hx

theorem smallSubtraction_represents
    (C : EMLCircuit V Scalar) (s : Scalar → ℂ) (U : Set ℂ)
    (u v z l o : V) (A B : ℂ → ℂ)
    (hu : C.WireValue s U u A) (hv : C.WireValue s U v B)
    (hz : C.WireValue s U z (fun _ => 0))
    (hl : C.WireValue s U l (fun _ => log 3))
    (ho : C.WireValue s U o (fun _ => 1))
    (hA : ∀ x ∈ U, ‖A x‖ < 1 / 2) (hB : ∀ x ∈ U, ‖B x‖ < 1 / 2) :
    (shiftedSubtraction C u v z l o).Represents s U (fun x => A x - B x) := by
  have hp := Real.two_le_pi
  apply shiftedSubtraction_represents C s U u v z l o A B hu hv hz hl ho
  · intro x hx
    exact ⟨by linarith [small_re (hA x hx)], by linarith [small_im (hA x hx)]⟩
  · intro x hx
    linarith [small_im (hB x hx)]
  · intro x hx
    rw [sub_im]
    have h : |(A x).im - (B x).im| < 1 := by
      linarith [abs_sub (A x).im (B x).im, small_im (hA x hx), small_im (hB x hx)]
    linarith

/-- Negate the second wire once, then use shifted subtraction. -/
def shiftedAddition (C : EMLCircuit V Scalar) (u v two z l o : V) :=
  shiftedSubtraction (zeroSubtractionCircuit C two v l z o)
    (Sum.inl (Sum.inl (Sum.inl u))) (.inr 3) (Sum.inl (Sum.inl (Sum.inl z)))
    (Sum.inl (Sum.inl (Sum.inl l))) (Sum.inl (Sum.inl (Sum.inl o)))

theorem shiftedAddition_stored (C : EMLCircuit V Scalar) (u v two z l o : V) :
    (shiftedAddition C u v two z l o).dag.storedGateCount = C.dag.storedGateCount + 22 := by
  unfold shiftedAddition
  rw [shiftedSubtraction_stored, zeroSubtraction_stored]

theorem shiftedAddition_represents
    (C : EMLCircuit V Scalar) (s : Scalar → ℂ) (U : Set ℂ)
    (u v two z l o : V) (A B : ℂ → ℂ)
    (hu : C.WireValue s U u A) (hv : C.WireValue s U v B)
    (ht : C.WireValue s U two (fun _ => 2)) (hz : C.WireValue s U z (fun _ => 0))
    (hl : C.WireValue s U l (fun _ => log 3))
    (ho : C.WireValue s U o (fun _ => 1))
    (hA : ∀ x ∈ U, -2 < (A x).re ∧ |(A x).im| < Real.pi)
    (hB : ∀ x ∈ U, |(B x).im| < Real.pi)
    (hAB : ∀ x ∈ U, |(A x + B x).im| < Real.pi) :
    (shiftedAddition C u v two z l o).Represents s U (fun x => A x + B x) := by
  let D := zeroSubtractionCircuit C two v l z o
  have hn : D.WireValue s U (.inr 3) (fun x => -B x) :=
    zeroSubtraction_represents C s U two v l z o B (r := 2) (by norm_num)
      (by simpa [WireValue] using ht) (fun x hx => ⟨hv x hx, hB x hx⟩)
      (by norm_num [WireValue] at hl ⊢; exact hl) hz ho
  have hold {w : V} {W : ℂ → ℂ} (h : C.WireValue s U w W) :
      D.WireValue s U (Sum.inl (Sum.inl (Sum.inl w))) W :=
    value_old _ (value_old _ (value_old _ h))
  simpa only [shiftedAddition, D, sub_neg_eq_add] using
    shiftedSubtraction_represents D s U _ _ _ _ _ A (fun x => -B x)
      (hold hu) hn (hold hz) (hold hl) (hold ho) hA
      (fun x hx => by simpa using hB x hx) (fun x hx => by simpa using hAB x hx)

theorem smallAddition_represents
    (C : EMLCircuit V Scalar) (s : Scalar → ℂ) (U : Set ℂ)
    (u v two z l o : V) (A B : ℂ → ℂ)
    (hu : C.WireValue s U u A) (hv : C.WireValue s U v B)
    (ht : C.WireValue s U two (fun _ => 2)) (hz : C.WireValue s U z (fun _ => 0))
    (hl : C.WireValue s U l (fun _ => log 3))
    (ho : C.WireValue s U o (fun _ => 1))
    (hA : ∀ x ∈ U, ‖A x‖ < 1 / 2) (hB : ∀ x ∈ U, ‖B x‖ < 1 / 2) :
    (shiftedAddition C u v two z l o).Represents s U (fun x => A x + B x) := by
  have hp := Real.two_le_pi
  apply shiftedAddition_represents C s U u v two z l o A B hu hv ht hz hl ho
  · intro x hx
    exact ⟨by linarith [small_re (hA x hx)], by linarith [small_im (hA x hx)]⟩
  · intro x hx
    linarith [small_im (hB x hx)]
  · intro x hx
    rw [add_im]
    have h : |(A x).im + (B x).im| < 1 := by
      linarith [abs_add_le (A x).im (B x).im, small_im (hA x hx), small_im (hB x hx)]
    linarith

/-- One exponential gate using the original one wire. -/
def exponentialFragment (w one : V) : Fragment V 1 :=
  Fragment.ofTable (fun _ i => Sum.inl (if i = 0 then w else one))
    (by intro j i k h; simp at h) (.inr 0)

theorem exponential_represents
    (C : EMLCircuit V Scalar) (s : Scalar → ℂ) (U : Set ℂ) (w o : V) (W : ℂ → ℂ)
    (hw : C.WireValue s U w W) (ho : C.WireValue s U o (fun _ => 1)) :
    ((exponentialFragment w o).extend C).Represents s U (fun x => exp (W x)) := by
  intro x hx
  let F := exponentialFragment w o
  rw [Fragment.eval_output]
  change (F.extend C).evalAt s (.inr 0) x = _
  rw [F.evalAt_new, show F.target 0 0 = Sum.inl w from rfl,
    show F.target 0 1 = Sum.inl o from rfl, Fragment.evalAt_old, Fragment.evalAt_old,
    hw x hx, ho x hx]
  simp [gate]

/-- Principal log, a real shift by the logarithm of the scale, and exponentiation. -/
def positiveScaling (C : EMLCircuit V Scalar) (a l r o : V) :=
  (exponentialFragment (.inr 3) (Sum.inl (Sum.inl o))).extend
    ((shiftFragment (.inr 2) (Sum.inl l) (Sum.inl r) (Sum.inl o)).extend
      ((logFragment a o).extend C))

theorem positiveScaling_stored (C : EMLCircuit V Scalar) (a l r o : V) :
    (positiveScaling C a l r o).dag.storedGateCount = C.dag.storedGateCount + 8 := by
  unfold positiveScaling
  rw [Fragment.storedGateCount_extend, Fragment.storedGateCount_extend,
    Fragment.storedGateCount_extend]

theorem positiveScaling_represents
    (C : EMLCircuit V Scalar) (s : Scalar → ℂ) (U : Set ℂ)
    (a l r o : V) (A : ℂ → ℂ) {c p q : ℝ}
    (hc : 0 < c) (hp : 0 < p) (hq : 0 < q) (hshift : q - p = Real.log c)
    (ha : C.WireValue s U a A) (hA : ∀ x ∈ U, 0 < (A x).re)
    (hl : C.WireValue s U l (fun _ => log (p : ℂ)))
    (hr : C.WireValue s U r (fun _ => log (q : ℂ)))
    (ho : C.WireValue s U o (fun _ => 1)) :
    (positiveScaling C a l r o).Represents s U (fun x => (c : ℂ) * A x) := by
  let L := logFragment a o
  let S := shiftFragment (V := V ⊕ Fin 3) (.inr 2) (Sum.inl l) (Sum.inl r) (Sum.inl o)
  have hslit x (hx : x ∈ U) : A x ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl (hA x hx))
  have hlog : (L.extend C).WireValue s U (.inr 2) (fun x => log (A x)) :=
    log_represents C s U a o A (fun x hx => ⟨ha x hx, hslit x hx⟩) ho
  have hs : (S.extend (L.extend C)).WireValue s U (.inr 3)
      (fun x => log (A x) + ((q - p : ℝ) : ℂ)) :=
    shift_represents (L.extend C) s U (.inr 2) (Sum.inl l) (Sum.inl r) (Sum.inl o)
      (fun x => log (A x)) hp hq
      (fun x hx => ⟨hlog x hx, by
        rw [log_im]
        exact (abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hA x hx))).trans (by linarith [Real.pi_pos])⟩)
      (value_old L hl) (value_old L hr) (value_old L ho)
  intro x hx
  have he := exponential_represents (S.extend (L.extend C)) s U (.inr 3)
    (Sum.inl (Sum.inl o)) _ hs (value_old S (value_old L ho)) x hx
  dsimp only at he
  rw [exp_add, hshift, ofReal_log hc.le, exp_log (ofReal_ne_zero.mpr hc.ne'),
    exp_log (slitPlane_ne_zero (hslit x hx)), mul_comm] at he
  exact he

/-- Shift by one, scale, and subtract the supplied real scale wire. -/
def smallScaling (C : EMLCircuit V Scalar) (u z logTwo l r scale o : V) :=
  subtractionCircuit
    (positiveScaling ((shiftFragment u z logTwo o).extend C)
      (.inr 3) (Sum.inl l) (Sum.inl r) (Sum.inl o))
    (.inr 0) (Sum.inl (Sum.inl (Sum.inl (Sum.inl scale))))
    (Sum.inl (Sum.inl (Sum.inl (Sum.inl o))))

theorem smallScaling_stored (C : EMLCircuit V Scalar) (u z t l r scale o : V) :
    (smallScaling C u z t l r scale o).dag.storedGateCount = C.dag.storedGateCount + 17 := by
  unfold smallScaling
  rw [subtraction_stored, positiveScaling_stored, Fragment.storedGateCount_extend]

theorem smallScaling_represents
    (C : EMLCircuit V Scalar) (s : Scalar → ℂ) (U : Set ℂ)
    (u z t l r scale o : V) (A : ℂ → ℂ) {c p q : ℝ}
    (hc : 0 < c) (hp : 0 < p) (hq : 0 < q) (hshift : q - p = Real.log c)
    (hu : C.WireValue s U u A) (hA : ∀ x ∈ U, ‖A x‖ < 1 / 2)
    (hz : C.WireValue s U z (fun _ => 0))
    (ht : C.WireValue s U t (fun _ => log 2))
    (hl : C.WireValue s U l (fun _ => log (p : ℂ)))
    (hr : C.WireValue s U r (fun _ => log (q : ℂ)))
    (hcw : C.WireValue s U scale (fun _ => (c : ℂ)))
    (ho : C.WireValue s U o (fun _ => 1)) :
    (smallScaling C u z t l r scale o).Represents s U (fun x => (c : ℂ) * A x) := by
  let F := shiftFragment u z t o
  have hhalf x (hx : x ∈ U) : 1 / 2 < (A x + 1).re := by
    simp
    linarith [small_re (hA x hx)]
  have hpos x (hx : x ∈ U) : 0 < (A x + 1).re := by linarith [hhalf x hx]
  have hf : (F.extend C).WireValue s U (.inr 3) (fun x => A x + 1) := by
    have h := shift_represents C s U u z t o A (a := 1) (b := 2) (by norm_num)
      (by norm_num) (fun x hx => ⟨hu x hx, by linarith [small_im (hA x hx), Real.two_le_pi]⟩)
      (by simpa [WireValue] using hz) (by simpa [WireValue] using ht) ho
    intro x hx
    have he := h x hx
    change (F.extend C).evalAt s (.inr 3) x = some (A x + ((2 - 1 : ℝ) : ℂ)) at he
    norm_num at he ⊢
    exact he
  let D := positiveScaling (F.extend C) (.inr 3) (Sum.inl l) (Sum.inl r) (Sum.inl o)
  have hd : D.WireValue s U (.inr 0) (fun x => (c : ℂ) * (A x + 1)) :=
    positiveScaling_represents (F.extend C) s U (.inr 3) (Sum.inl l) (Sum.inl r)
      (Sum.inl o) _ hc hp hq hshift hf hpos (value_old F hl) (value_old F hr) (value_old F ho)
  have hold {w : V} {W : ℂ → ℂ} (h : C.WireValue s U w W) :
      D.WireValue s U (Sum.inl (Sum.inl (Sum.inl (Sum.inl w)))) W :=
    value_old _ (value_old _ (value_old _ (value_old _ h)))
  have hs := subtraction_represents D s U (.inr 0)
    (Sum.inl (Sum.inl (Sum.inl (Sum.inl scale))))
    (Sum.inl (Sum.inl (Sum.inl (Sum.inl o))))
    (fun x => (c : ℂ) * (A x + 1)) (fun _ => (c : ℂ))
    (fun x hx => ⟨hd x hx, by simpa [mul_re] using mul_pos hc (hpos x hx)⟩)
    (fun x hx => ⟨hold hcw x hx, by simpa using Real.pi_pos⟩) (hold ho)
  intro x hx
  have he : (c : ℂ) * (A x + 1) - (c : ℂ) = (c : ℂ) * A x := by ring
  simpa only [smallScaling, D, F, he] using hs x hx

/-- Vertex type of a shifted addition, including every stored gate. -/
abbrev AdditionVertices (V : Type*) :=
  (((((((V ⊕ Fin 3) ⊕ Fin 2) ⊕ Fin 4) ⊕ Fin 4) ⊕ Fin 3) ⊕ Fin 2) ⊕ Fin 4)

/-- The original wire as seen after shifted addition. -/
def additionInput (w : V) : AdditionVertices V :=
  .inl (.inl (.inl (.inl (.inl (.inl (.inl w))))))

private theorem additionInput_value
    {C : EMLCircuit V Scalar} {s : Scalar → ℂ} {U : Set ℂ}
    {u v two z three o w : V} {W : ℂ → ℂ} (hw : C.WireValue s U w W) :
    (shiftedAddition C u v two z three o).WireValue s U (additionInput w) W := by
  simpa [WireValue, shiftedAddition, shiftedSubtraction, zeroSubtractionCircuit,
    subtractionCircuit, additionInput] using hw

private theorem shiftOne_value
    {C : EMLCircuit V Scalar} {s : Scalar → ℂ} {U : Set ℂ} {w z twoLog o : V}
    {W : ℂ → ℂ} (hw : C.WireValue s U w W) (hs : ∀ x ∈ U, |(W x).im| < Real.pi)
    (hz : C.WireValue s U z (fun _ => 0)) (ht : C.WireValue s U twoLog (fun _ => log 2))
    (ho : C.WireValue s U o (fun _ => 1)) :
    ((shiftFragment w z twoLog o).extend C).WireValue s U (.inr 3) (fun x => W x + 1) := by
  have h := shift_represents C s U w z twoLog o W (a := 1) (b := 2) zero_lt_one
    (by norm_num) (fun x hx => ⟨hw x hx, hs x hx⟩)
    (by simpa [WireValue] using hz) (by simpa [WireValue] using ht) ho
  intro x hx
  have he := h x hx
  change ((shiftFragment w z twoLog o).extend C).evalAt s (.inr 3) x =
    some (W x + ((2 - 1 : ℝ) : ℂ)) at he
  norm_num at he ⊢
  exact he

/-- Shift the supplied wire by one, then take its principal logarithm. -/
def shiftedLog (C : EMLCircuit V Scalar) (w z twoLog o : V) :=
  (logFragment (.inr 3) (Sum.inl o)).extend ((shiftFragment w z twoLog o).extend C)

private theorem shiftedLog_stored (C : EMLCircuit V Scalar) (w z twoLog o : V) :
    (shiftedLog C w z twoLog o).dag.storedGateCount = C.dag.storedGateCount + 7 := by
  unfold shiftedLog
  rw [Fragment.storedGateCount_extend, Fragment.storedGateCount_extend]

private theorem small_shift_re {w : ℂ} (h : ‖w‖ < 1 / 2) : 1 / 2 < (w + 1).re := by
  simp
  linarith [small_re h]

private theorem small_shift_slit {w : ℂ} (h : ‖w‖ < 1 / 2) : w + 1 ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (by linarith [small_shift_re h]))

private theorem shiftedLog_value
    {C : EMLCircuit V Scalar} {s : Scalar → ℂ} {U : Set ℂ} {w z twoLog o : V}
    {W : ℂ → ℂ} (hw : C.WireValue s U w W) (hs : ∀ x ∈ U, ‖W x‖ < 1 / 2)
    (hz : C.WireValue s U z (fun _ => 0)) (ht : C.WireValue s U twoLog (fun _ => log 2))
    (ho : C.WireValue s U o (fun _ => 1)) :
    (shiftedLog C w z twoLog o).WireValue s U (.inr 2) (fun x => log (W x + 1)) := by
  let F := shiftFragment w z twoLog o
  have hf := shiftOne_value hw (fun x hx => by linarith [small_im (hs x hx), Real.two_le_pi])
    hz ht ho
  exact log_represents (F.extend C) s U (.inr 3) (.inl o) (fun x => W x + 1)
    (fun x hx => ⟨hf x hx, small_shift_slit (hs x hx)⟩) (value_old F ho)

private theorem small_shift_arg {w : ℂ} (h : ‖w‖ < 1 / 2) :
    |arg (w + 1)| < Real.pi / 4 := by
  have hp := Real.pi_pos
  have hre := small_shift_re h
  have hr : 0 < (w + 1).re := by linarith
  have him : |(w + 1).im| < (w + 1).re := by
    simpa using (small_im h).trans hre
  have ha := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hr)
  have ht : |Real.tan (arg (w + 1))| < 1 := by
    rw [tan_arg, abs_div, abs_of_pos hr, div_lt_iff₀ hr]
    simpa using him
  have hq : Real.pi / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  have hnq : -(Real.pi / 4) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  have hm := abs_lt.mp ha
  refine abs_lt.mpr ⟨?_, ?_⟩
  · apply (Real.strictMonoOn_tan.lt_iff_lt hnq hm).mp
    rw [Real.tan_neg, Real.tan_pi_div_four]
    exact (abs_lt.mp ht).1
  · apply (Real.strictMonoOn_tan.lt_iff_lt hm hq).mp
    rw [Real.tan_pi_div_four]
    exact (abs_lt.mp ht).2

private theorem small_shift_log_re {w : ℂ} (h : ‖w‖ < 1 / 2) :
    -Real.log 2 < (log (w + 1)).re := by
  rw [log_re, ← Real.log_inv]
  apply Real.log_lt_log (by norm_num)
  have hre := small_shift_re h
  have hnorm := abs_re_le_norm (w + 1)
  linarith [le_abs_self (w + 1).re]

private theorem small_shift_log_sum_im {a b : ℂ} (ha : ‖a‖ < 1 / 2) (hb : ‖b‖ < 1 / 2) :
    |(log (a + 1) + log (b + 1)).im| < Real.pi / 2 := by
  rw [add_im, log_im, log_im]
  linarith [abs_add_le (arg (a + 1)) (arg (b + 1)), small_shift_arg ha, small_shift_arg hb]

/-- Construct the final subtrahend `u + v + 1` first, retaining the operand wires. -/
def multiplicationBase (C : EMLCircuit V Scalar) (u v two z logTwo logThree o : V) :=
  (shiftFragment (.inr 3) (additionInput z) (additionInput logTwo) (additionInput o)).extend
    (shiftedAddition C u v two z logThree o)

/-- Append the two shifted logarithms to the same DAG. -/
def multiplicationLogs (C : EMLCircuit V Scalar) (u v z logTwo o : V) :=
  shiftedLog (shiftedLog C u z logTwo o)
    (Sum.inl (Sum.inl v)) (Sum.inl (Sum.inl z))
    (Sum.inl (Sum.inl logTwo)) (Sum.inl (Sum.inl o))

/-- The original wire as seen after appending both shifted logarithms. -/
def logsInput (w : V) : (((V ⊕ Fin 4) ⊕ Fin 3) ⊕ Fin 4) ⊕ Fin 3 :=
  .inl (.inl (.inl (.inl w)))

/-- Compose the two shifted logarithms, shifted addition on the logs, exponentiation,
and subtraction of the small-input sum shifted by one. -/
def smallMultiplication (C : EMLCircuit V Scalar) (u v two z logTwo logThree o : V) :=
  let B := multiplicationBase C u v two z logTwo logThree o
  let original w : AdditionVertices V ⊕ Fin 4 := Sum.inl (additionInput w)
  let L := multiplicationLogs B (original u) (original v)
    (original z) (original logTwo) (original o)
  let S := shiftedAddition L (.inl (.inl (.inr 2))) (.inr 2)
    (logsInput (original two)) (logsInput (original z)) (logsInput (original logThree))
    (logsInput (original o))
  let one := additionInput (logsInput (original o))
  let E := (exponentialFragment (.inr 3) one).extend S
  subtractionCircuit E (.inr 0) (Sum.inl (additionInput (logsInput (.inr 3)))) (Sum.inl one)

theorem smallMultiplication_stored (C : EMLCircuit V Scalar) (u v two z logTwo logThree o : V) :
    (smallMultiplication C u v two z logTwo logThree o).dag.storedGateCount = C.dag.storedGateCount + 68 := by
  unfold smallMultiplication
  dsimp only
  rw [subtraction_stored, Fragment.storedGateCount_extend, shiftedAddition_stored]
  unfold multiplicationLogs multiplicationBase
  rw [shiftedLog_stored, shiftedLog_stored, Fragment.storedGateCount_extend, shiftedAddition_stored]

theorem smallMultiplication_represents
    (C : EMLCircuit V Scalar) (s : Scalar → ℂ) (U : Set ℂ)
    (u v two z logTwo logThree o : V) (A B : ℂ → ℂ)
    (hu : C.WireValue s U u A) (hv : C.WireValue s U v B)
    (ht : C.WireValue s U two (fun _ => 2)) (hz : C.WireValue s U z (fun _ => 0))
    (hlt : C.WireValue s U logTwo (fun _ => log 2))
    (hl : C.WireValue s U logThree (fun _ => log 3))
    (ho : C.WireValue s U o (fun _ => 1))
    (hA : ∀ x ∈ U, ‖A x‖ < 1 / 2) (hB : ∀ x ∈ U, ‖B x‖ < 1 / 2) :
    (smallMultiplication C u v two z logTwo logThree o).Represents s U (fun x => A x * B x) := by
  let D := shiftedAddition C u v two z logThree o
  let F := shiftFragment (.inr 3) (additionInput z) (additionInput logTwo) (additionInput o)
  let base := F.extend D
  let original (w : V) : AdditionVertices V ⊕ Fin 4 := Sum.inl (additionInput w)
  have old {w : V} {W : ℂ → ℂ} (h : C.WireValue s U w W) :
      base.WireValue s U (original w) W :=
    value_old F (additionInput_value h)
  have hsum x (hx : x ∈ U) : |(A x + B x).im| < 1 := by
    rw [add_im]
    linarith [abs_add_le (A x).im (B x).im, small_im (hA x hx), small_im (hB x hx)]
  have hd : D.WireValue s U (.inr 3) (fun x => A x + B x) :=
    smallAddition_represents C s U u v two z logThree o A B hu hv ht hz hl ho hA hB
  have hbase : base.WireValue s U (.inr 3) (fun x => A x + B x + 1) :=
    shiftOne_value hd (fun x hx => by linarith [hsum x hx, Real.two_le_pi])
      (additionInput_value hz) (additionInput_value hlt) (additionInput_value ho)
  let L₁ := shiftedLog base (original u) (original z) (original logTwo) (original o)
  let L := multiplicationLogs base (original u) (original v)
    (original z) (original logTwo) (original o)
  have old₁ {w W} (h : base.WireValue s U w W) :
      L₁.WireValue s U (.inl (.inl w)) W := value_old _ (value_old _ h)
  have logsOld {w W} (h : base.WireValue s U w W) :
      L.WireValue s U (logsInput w) W := value_old _ (value_old _ (old₁ h))
  have hq : L₁.WireValue s U (.inr 2) (fun x => log (A x + 1)) :=
    shiftedLog_value (old hu) hA (old hz) (old hlt) (old ho)
  have hq' : L.WireValue s U (.inl (.inl (.inr 2))) (fun x => log (A x + 1)) :=
    value_old _ (value_old _ hq)
  have hr : L.WireValue s U (.inr 2) (fun x => log (B x + 1)) :=
    shiftedLog_value (old₁ (old hv)) hB (old₁ (old hz)) (old₁ (old hlt)) (old₁ (old ho))
  let S := shiftedAddition L (.inl (.inl (.inr 2))) (.inr 2)
    (logsInput (original two)) (logsInput (original z)) (logsInput (original logThree))
    (logsInput (original o))
  let one := additionInput (logsInput (original o))
  have hlogs : S.WireValue s U (.inr 3) (fun x => log (A x + 1) + log (B x + 1)) := by
    apply shiftedAddition_represents L s U (.inl (.inl (.inr 2))) (.inr 2)
      (logsInput (original two)) (logsInput (original z)) (logsInput (original logThree))
      (logsInput (original o)) (fun x => log (A x + 1)) (fun x => log (B x + 1)) hq' hr
      (logsOld (old ht)) (logsOld (old hz)) (logsOld (old hl)) (logsOld (old ho))
    · intro x hx
      have hlog2 := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
      exact ⟨by linarith [small_shift_log_re (hA x hx)],
        by rw [log_im]; linarith [small_shift_arg (hA x hx), Real.pi_pos]⟩
    · intro x hx
      rw [log_im]
      linarith [small_shift_arg (hB x hx), Real.pi_pos]
    · intro x hx
      linarith [small_shift_log_sum_im (hA x hx) (hB x hx), Real.pi_pos]
  let E := exponentialFragment (V := AdditionVertices _) (.inr 3) one
  have hone : S.WireValue s U one (fun _ => 1) := additionInput_value (logsOld (old ho))
  have hproduct x (hx : x ∈ U) :
      exp (log (A x + 1) + log (B x + 1)) = (A x + 1) * (B x + 1) := by
    rw [exp_add, exp_log (slitPlane_ne_zero (small_shift_slit (hA x hx))),
      exp_log (slitPlane_ne_zero (small_shift_slit (hB x hx)))]
  have he : (E.extend S).WireValue s U (.inr 0) (fun x => (A x + 1) * (B x + 1)) := by
    intro x hx
    have h := exponential_represents S s U (.inr 3) one _ hlogs hone x hx
    exact h.trans (congrArg some (hproduct x hx))
  have hpos x (hx : x ∈ U) : 0 < ((A x + 1) * (B x + 1)).re := by
    rw [← hproduct x hx, exp_re]
    apply mul_pos (Real.exp_pos _)
    exact Real.cos_pos_of_mem_Ioo (abs_lt.mp (small_shift_log_sum_im (hA x hx) (hB x hx)))
  have hs := subtraction_represents (E.extend S) s U (.inr 0)
    (Sum.inl (additionInput (logsInput (.inr 3)))) (Sum.inl one)
    (fun x => (A x + 1) * (B x + 1)) (fun x => A x + B x + 1)
    (fun x hx => ⟨he x hx, hpos x hx⟩)
    (fun x hx => ⟨value_old E (additionInput_value (logsOld hbase)) x hx,
      by rw [add_im, one_im, add_zero]; linarith [hsum x hx, Real.two_le_pi]⟩)
    (value_old E hone)
  intro x hx
  have h : (A x + 1) * (B x + 1) - (A x + B x + 1) = A x * B x := by ring
  simpa only [smallMultiplication, multiplicationBase, D, F, base, original, L, S, one, E, h]
    using hs x hx

end Incidence.EMLCircuit
