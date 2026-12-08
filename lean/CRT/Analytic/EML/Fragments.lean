module

public import CRT.Analytic.EML.Principal

@[expose] public section

namespace Incidence.EMLCircuit

open Complex

variable {V Scalar : Type*} [Fintype V]

/-- A fragment specifies ordered operand wires for each new gate. A gate can
read an original wire or an earlier new gate. The output can select any wire. -/
structure Fragment (V : Type*) (n : Nat) where
  operand (j : Fin n) : Fin 2 → V ⊕ Fin j.val
  output : V ⊕ Fin n

namespace Fragment

def target {n : Nat} (F : Fragment V n) (j : Fin n) (i : Fin 2) : V ⊕ Fin n :=
  (F.operand j i).map id (Fin.castLE j.isLt.le)

variable {n : Nat} (C : EMLCircuit V Scalar) (F : Fragment V n)

def node (_ : Fragment V n) : V ⊕ Fin n → OperandNode Unit Scalar Unit
  | .inl v => C.dag.node v
  | .inr _ => .gate () 2

def operandAt (v : V ⊕ Fin n) : Fin (F.node C v).arity → V ⊕ Fin n :=
  match v with
  | .inl w => fun i => .inl (C.dag.operand w i)
  | .inr j => F.target j

def rank (_ : Fragment V n) : V ⊕ Fin n → Fin (C.dag.rankBound + n)
  | .inl v => Fin.castLE (Nat.le_add_right _ _) (C.dag.rank v)
  | .inr j => ⟨C.dag.rankBound + j.val, Nat.add_lt_add_left j.isLt _⟩

def extend : EMLCircuit (V ⊕ Fin n) Scalar where
  dag :=
    { rankBound := C.dag.rankBound + n
      rank := F.rank C
      node := F.node C
      operand := F.operandAt C
      operand_lt := by
        intro v i
        cases v with
        | inl v => exact C.dag.operand_lt v i
        | inr j =>
          change (F.rank C (F.target j i)).val < C.dag.rankBound + j.val
          unfold target
          cases h : F.operand j i with
          | inl v =>
            have hv := (C.dag.rank v).isLt
            change (C.dag.rank v).val < C.dag.rankBound + j.val
            omega
          | inr k => exact Nat.add_lt_add_left k.isLt _
      outputCount := 1
      output := fun _ => F.output }
  binary := by
    intro v m h
    cases v with
    | inl v => exact C.binary v m h
    | inr j => exact (OperandNode.gate.inj h).2.symm
  singleOutput := rfl

theorem storedGateCount_extend :
    (F.extend C).dag.storedGateCount = C.dag.storedGateCount + n := by
  let e : (F.extend C).dag.Gate ≃ C.dag.Gate ⊕ Fin n :=
    { toFun := fun ⟨v, h⟩ => match v with
        | .inl w => .inl ⟨w, h⟩
        | .inr j => .inr j
      invFun := fun v => match v with
        | .inl w => ⟨.inl w.val, w.property⟩
        | .inr j => ⟨.inr j, rfl⟩
      left_inv := by rintro ⟨v, h⟩; cases v <;> rfl
      right_inv := by intro v; cases v <;> rfl }
  rw [OperandDAG.storedGateCount, Nat.card_congr e, Nat.card_sum, Nat.card_fin]
  rfl

@[simp] theorem evalAt_old (s : Scalar → ℂ) (x : ℂ) (v : V) :
    (F.extend C).evalAt s (.inl v) x = C.evalAt s v x := by
  cases h : C.dag.node v with
  | input a => rw [(F.extend C).evalAt_input (v := .inl v) h, C.evalAt_input h]
  | scalar a => rw [(F.extend C).evalAt_scalar (v := .inl v) h, C.evalAt_scalar h]
  | gate label m =>
    cases label
    rw [(F.extend C).evalAt_gate (v := .inl v) h, C.evalAt_gate h]
    change gate ((F.extend C).evalAt s (.inl (C.dag.operand v (C.port v h 0))) x)
      ((F.extend C).evalAt s (.inl (C.dag.operand v (C.port v h 1))) x) = _
    rw [evalAt_old s x _, evalAt_old s x _]
termination_by (C.dag.rank v).val
decreasing_by all_goals exact C.dag.operand_lt v _

theorem evalAt_new (s : Scalar → ℂ) (x : ℂ) (j : Fin n) :
    (F.extend C).evalAt s (.inr j) x =
      gate ((F.extend C).evalAt s (F.target j 0) x)
        ((F.extend C).evalAt s (F.target j 1) x) :=
  (F.extend C).evalAt_gate (show (F.extend C).dag.node (.inr j) = .gate () 2 from rfl)

theorem eval_output (s : Scalar → ℂ) (x : ℂ) :
    (F.extend C).eval s x = (F.extend C).evalAt s F.output x := rfl

end Fragment

/-- Turn an operand table indexed by gate number into ranked wiring. -/
def Fragment.ofTable {n : Nat} (rows : Nat → Fin 2 → V ⊕ Nat)
    (earlier : ∀ j : Fin n, ∀ i, ∀ k, rows j.val i = .inr k → k < j.val)
    (output : V ⊕ Fin n) : Fragment V n where
  operand j i := match h : rows j.val i with
    | .inl v => .inl v
    | .inr k => .inr ⟨k, earlier j i k h⟩
  output := output

/-- Four gates above the supplied operand, log scalars, and one wire. -/
def shiftFragment (w logA logB one : V) : Fragment V 4 :=
  Fragment.ofTable (fun j i =>
    match j with
    | 0 => if i = 0 then .inl w else .inl one
    | 1 => if i = 0 then .inl logA else .inr 0
    | 2 => if i = 0 then .inr 1 else .inl one
    | _ => if i = 0 then .inl logB else .inr 2)
    (by
      intro j i k h
      have hj := j.isLt
      interval_cases j.val <;> fin_cases i <;> simp_all
      omega)
    (.inr 3)

private theorem gate_one (u : ℂ) : gate (some u) (some 1) = some (exp u) := by
  simp [gate]

private theorem exp_mem_of_strip {u : ℂ} (h : |u.im| < Real.pi) : exp u ∈ slitPlane :=
  expOpenPartialHomeomorph.map_source (show u ∈ expOpenPartialHomeomorph.source from abs_lt.mp h)

private theorem log_exp_of_strip {u : ℂ} (h : |u.im| < Real.pi) : log (exp u) = u :=
  log_exp (abs_lt.mp h).1 (abs_lt.mp h).2.le

private theorem eval_reflect (l u : ℂ) (h : |u.im| < Real.pi) :
    gate (some l) (gate (some u) (some 1)) = some (exp l - u) := by
  rw [gate_one]
  simp [gate, exp_mem_of_strip h, log_exp_of_strip h]

theorem shift_eval_eq (C : EMLCircuit V Scalar) (s : Scalar → ℂ) (x : ℂ)
    (w l r one : V) :
    ((shiftFragment w l r one).extend C).eval s x =
      gate (C.evalAt s r x)
        (gate (gate (C.evalAt s l x) (gate (C.evalAt s w x) (C.evalAt s one x)))
          (C.evalAt s one x)) := by
  let F := shiftFragment w l r one
  rw [Fragment.eval_output]
  change (F.extend C).evalAt s (.inr 3) x = _
  rw [F.evalAt_new]
  simp only [show F.target 3 0 = .inl r from rfl,
    show F.target 3 1 = .inr 2 from rfl, F.evalAt_new C s x 2,
    show F.target 2 0 = .inr 1 from rfl,
    show F.target 2 1 = .inl one from rfl, F.evalAt_new C s x 1,
    show F.target 1 0 = .inl l from rfl,
    show F.target 1 1 = .inr 0 from rfl, F.evalAt_new C s x 0,
    show F.target 0 0 = .inl w from rfl,
    show F.target 0 1 = .inl one from rfl, Fragment.evalAt_old]

theorem shift_represents (C : EMLCircuit V Scalar) (s : Scalar → ℂ) (U : Set ℂ)
    (w l r one : V) (W : ℂ → ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ x ∈ U, C.evalAt s w x = some (W x) ∧ |(W x).im| < Real.pi)
    (hl : ∀ x ∈ U, C.evalAt s l x = some (log (a : ℂ)))
    (hr : ∀ x ∈ U, C.evalAt s r x = some (log (b : ℂ)))
    (ho : ∀ x ∈ U, C.evalAt s one x = some 1) :
    ((shiftFragment w l r one).extend C).Represents s U (fun x => W x + ((b - a : ℝ) : ℂ)) := by
  intro x hx
  obtain ⟨he, hs⟩ := hw x hx
  rw [shift_eval_eq, he, hl x hx, hr x hx, ho x hx, eval_reflect _ _ hs,
    exp_log (ofReal_ne_zero.mpr ha.ne')]
  have hnext : |((a : ℂ) - W x).im| < Real.pi := by simpa using hs
  rw [eval_reflect _ _ hnext, exp_log (ofReal_ne_zero.mpr hb.ne'), ofReal_sub]
  congr 1
  ring

/-- The inner exponential and its reflection through a supplied log wire. -/
def reflectionFragment (w l one : V) : Fragment V 2 :=
  Fragment.ofTable (fun j i =>
    if j = 0 then (if i = 0 then .inl w else .inl one)
    else if i = 0 then .inl l else .inr 0)
    (by
      intro j i k h
      have hj := j.isLt
      interval_cases j.val <;> fin_cases i <;> simp_all)
    (.inr 1)

theorem reflection_eval_eq (C : EMLCircuit V Scalar) (s : Scalar → ℂ) (x : ℂ)
    (w l one : V) :
    ((reflectionFragment w l one).extend C).eval s x =
      gate (C.evalAt s l x) (gate (C.evalAt s w x) (C.evalAt s one x)) := by
  let F := reflectionFragment w l one
  rw [Fragment.eval_output]
  change (F.extend C).evalAt s (.inr 1) x = _
  rw [F.evalAt_new]
  simp only [show F.target 1 0 = .inl l from rfl,
    show F.target 1 1 = .inr 0 from rfl, F.evalAt_new C s x 0,
    show F.target 0 0 = .inl w from rfl,
    show F.target 0 1 = .inl one from rfl, Fragment.evalAt_old]

/-- The three-gate logarithm, sharing the same supplied one wire. -/
def logFragment (a one : V) : Fragment V 3 :=
  Fragment.ofTable (fun j i =>
    match j with
    | 0 => if i = 0 then .inl one else .inl a
    | 1 => if i = 0 then .inr 0 else .inl one
    | _ => if i = 0 then .inl one else .inr 1)
    (by
      intro j i k h
      have hj := j.isLt
      interval_cases j.val <;> fin_cases i <;> simp_all)
    (.inr 2)

theorem log_eval_eq (C : EMLCircuit V Scalar) (s : Scalar → ℂ) (x : ℂ)
    (a one : V) :
    ((logFragment a one).extend C).eval s x =
      gate (C.evalAt s one x)
        (gate (gate (C.evalAt s one x) (C.evalAt s a x)) (C.evalAt s one x)) := by
  let F := logFragment a one
  rw [Fragment.eval_output]
  change (F.extend C).evalAt s (.inr 2) x = _
  rw [F.evalAt_new]
  simp only [show F.target 2 0 = .inl one from rfl,
    show F.target 2 1 = .inr 1 from rfl, F.evalAt_new C s x 1,
    show F.target 1 0 = .inr 0 from rfl,
    show F.target 1 1 = .inl one from rfl, F.evalAt_new C s x 0,
    show F.target 0 0 = .inl one from rfl,
    show F.target 0 1 = .inl a from rfl, Fragment.evalAt_old]

theorem log_represents (C : EMLCircuit V Scalar) (s : Scalar → ℂ) (U : Set ℂ)
    (a one : V) (A : ℂ → ℂ)
    (ha : ∀ x ∈ U, C.evalAt s a x = some (A x) ∧ A x ∈ slitPlane)
    (ho : ∀ x ∈ U, C.evalAt s one x = some 1) :
    ((logFragment a one).extend C).Represents s U (fun x => log (A x)) := by
  intro x hx
  obtain ⟨he, hs⟩ := ha x hx
  have hstrip : |(exp 1 - log (A x)).im| < Real.pi := by
    have him : (exp (1 : ℂ)).im = 0 := by simp [exp_im]
    rw [sub_im, him, zero_sub, abs_neg, log_im, abs_lt]
    exact ⟨neg_pi_lt_arg _, (arg_le_pi _).lt_of_ne (slitPlane_arg_ne_pi hs)⟩
  have hi : gate (some 1) (some (A x)) = some (exp 1 - log (A x)) := by
    simp [gate, hs]
  rw [log_eval_eq, he, ho x hx, hi, eval_reflect _ _ hstrip, sub_sub_cancel]

/-- Subtraction has a three-gate logarithm followed by a two-gate reflection. -/
def subtractionCircuit (C : EMLCircuit V Scalar) (a b one : V) :
    EMLCircuit ((V ⊕ Fin 3) ⊕ Fin 2) Scalar :=
  (reflectionFragment (.inl b) (.inr 2) (.inl one)).extend ((logFragment a one).extend C)

theorem subtraction_stored (C : EMLCircuit V Scalar) (a b one : V) :
    (subtractionCircuit C a b one).dag.storedGateCount = C.dag.storedGateCount + 5 := by
  unfold subtractionCircuit
  rw [Fragment.storedGateCount_extend, Fragment.storedGateCount_extend]

theorem subtraction_represents (C : EMLCircuit V Scalar) (s : Scalar → ℂ) (U : Set ℂ)
    (a b one : V) (A B : ℂ → ℂ)
    (ha : ∀ x ∈ U, C.evalAt s a x = some (A x) ∧ 0 < (A x).re)
    (hb : ∀ x ∈ U, C.evalAt s b x = some (B x) ∧ |(B x).im| < Real.pi)
    (ho : ∀ x ∈ U, C.evalAt s one x = some 1) :
    (subtractionCircuit C a b one).Represents s U (fun x => A x - B x) := by
  have ha' : ∀ x ∈ U, C.evalAt s a x = some (A x) ∧ A x ∈ slitPlane :=
    fun x hx => ⟨(ha x hx).1, mem_slitPlane_iff.mpr (Or.inl (ha x hx).2)⟩
  intro x hx
  obtain ⟨he, hs⟩ := hb x hx
  have hl := log_represents C s U a one A ha' ho x hx
  change ((logFragment a one).extend C).evalAt s (.inr 2) x = _ at hl
  unfold subtractionCircuit
  rw [reflection_eval_eq, hl, Fragment.evalAt_old, Fragment.evalAt_old, he, ho x hx,
    eval_reflect _ _ hs, exp_log (slitPlane_ne_zero (ha' x hx).2)]

/-- Negation by subtraction from a supplied positive constant and a shift back
to zero. For a supplied positive constant `r`, the log wire gives `log (r + 1)`. -/
def zeroSubtractionCircuit (C : EMLCircuit V Scalar) (c b logC zero one : V) :
    EMLCircuit (((V ⊕ Fin 3) ⊕ Fin 2) ⊕ Fin 4) Scalar :=
  (shiftFragment (.inr 1) (Sum.inl (Sum.inl logC)) (Sum.inl (Sum.inl zero))
    (Sum.inl (Sum.inl one))).extend (subtractionCircuit C c b one)

theorem zeroSubtraction_stored (C : EMLCircuit V Scalar) (c b l z one : V) :
    (zeroSubtractionCircuit C c b l z one).dag.storedGateCount = C.dag.storedGateCount + 9 := by
  unfold zeroSubtractionCircuit
  rw [Fragment.storedGateCount_extend, subtraction_stored]

theorem zeroSubtraction_represents (C : EMLCircuit V Scalar) (s : Scalar → ℂ) (U : Set ℂ)
    (c b l z one : V) (B : ℂ → ℂ) {r : ℝ} (hp : 0 < r)
    (hc : ∀ x ∈ U, C.evalAt s c x = some (r : ℂ))
    (hb : ∀ x ∈ U, C.evalAt s b x = some (B x) ∧ |(B x).im| < Real.pi)
    (hl : ∀ x ∈ U, C.evalAt s l x = some (log ((r + 1 : ℝ) : ℂ)))
    (hz : ∀ x ∈ U, C.evalAt s z x = some 0)
    (ho : ∀ x ∈ U, C.evalAt s one x = some 1) :
    (zeroSubtractionCircuit C c b l z one).Represents s U (fun x => -B x) := by
  have hd := subtraction_represents C s U c b one (fun _ => (r : ℂ)) B
    (fun x hx => ⟨hc x hx, by simpa using hp⟩) hb ho
  have he := shift_represents (subtractionCircuit C c b one) s U (.inr 1)
    (Sum.inl (Sum.inl l)) (Sum.inl (Sum.inl z)) (Sum.inl (Sum.inl one))
    (fun x => (r : ℂ) - B x) (a := r + 1) (by linarith) (b := 1) zero_lt_one
    (fun x hx => ⟨hd x hx, by simpa using (hb x hx).2⟩)
    (fun x hx => by simpa [subtractionCircuit] using hl x hx)
    (fun x hx => by simpa [subtractionCircuit] using hz x hx)
    (fun x hx => by simpa [subtractionCircuit] using ho x hx)
  intro x hx
  have h := he x hx
  have hvalue : (r : ℂ) - B x + ((1 - (r + 1) : ℝ) : ℂ) = -B x := by
    push_cast
    ring
  simpa only [zeroSubtractionCircuit, hvalue] using h

end Incidence.EMLCircuit
