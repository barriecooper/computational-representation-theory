module

public import Incidence.OperandDAG
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace Incidence

/-- One coordinate, named scalar leaves, and binary EML gates. -/
structure EMLCircuit (V Scalar : Type*) [Fintype V] where
  dag : OperandDAG V Unit Scalar Unit
  binary : ∀ v n, dag.node v = .gate () n → n = 2
  singleOutput : dag.outputCount = 1

namespace EMLCircuit

open Complex

variable {V Scalar : Type*} [Fintype V] (C : EMLCircuit V Scalar)

def output : V := C.dag.output ⟨0, by rw [C.singleOutput]; decide⟩

def port (v : V) {n : Nat} (h : C.dag.node v = .gate () n) (i : Fin 2) :
    C.dag.Port v :=
  Fin.cast (by rw [h, OperandNode.arity, C.binary v n h]) i

/-- The total extension uses Mathlib's total logarithm. Its domain of principal
evaluation is tracked independently by `safe`. -/
noncomputable def value (s : Scalar → ℂ) (v : V) (x : ℂ) : ℂ :=
  match h : C.dag.node v with
  | .input _ => x
  | .scalar a => s a
  | .gate () _ =>
    exp (value s (C.dag.operand v (C.port v h 0)) x) -
      log (value s (C.dag.operand v (C.port v h 1)) x)
termination_by (C.dag.rank v).val
decreasing_by all_goals exact C.dag.operand_lt v _

def safe (s : Scalar → ℂ) (v : V) (x : ℂ) : Prop :=
  match h : C.dag.node v with
  | .input _ | .scalar _ => True
  | .gate () _ =>
    safe s (C.dag.operand v (C.port v h 0)) x ∧
    safe s (C.dag.operand v (C.port v h 1)) x ∧
    C.value s (C.dag.operand v (C.port v h 1)) x ∈ slitPlane
termination_by (C.dag.rank v).val
decreasing_by all_goals exact C.dag.operand_lt v _

private theorem value_input {s v x a} (h : C.dag.node v = .input a) :
    C.value s v x = x := by
  rw [value]
  split <;> simp_all

private theorem value_scalar {s v x a} (h : C.dag.node v = .scalar a) :
    C.value s v x = s a := by
  rw [value]
  split <;> simp_all

private theorem value_gate {s v x n} (h : C.dag.node v = .gate () n) :
    C.value s v x = exp (C.value s (C.dag.operand v (C.port v h 0)) x) -
      log (C.value s (C.dag.operand v (C.port v h 1)) x) := by
  rw [value]
  split
  · simp_all
  · simp_all
  · rename_i m hm
    have he : n = m := OperandNode.gate.inj (h.symm.trans hm) |>.2
    subst m
    rfl

private theorem safe_input {s v x a} (h : C.dag.node v = .input a) :
    C.safe s v x := by
  rw [safe]
  split <;> simp_all

private theorem safe_scalar {s v x a} (h : C.dag.node v = .scalar a) :
    C.safe s v x := by
  rw [safe]
  split <;> simp_all

private theorem safe_gate {s v x n} (h : C.dag.node v = .gate () n) :
    C.safe s v x ↔ C.safe s (C.dag.operand v (C.port v h 0)) x ∧
      C.safe s (C.dag.operand v (C.port v h 1)) x ∧
      C.value s (C.dag.operand v (C.port v h 1)) x ∈ slitPlane := by
  rw [safe]
  split
  · simp_all
  · simp_all
  · rename_i m hm
    have he : n = m := OperandNode.gate.inj (h.symm.trans hm) |>.2
    subst m
    rfl

noncomputable def evalAt (s : Scalar → ℂ) (v : V) (x : ℂ) : Option ℂ :=
  open Classical in
  if C.safe s v x then some (C.value s v x) else none

noncomputable def eval (s : Scalar → ℂ) (x : ℂ) : Option ℂ :=
  C.evalAt s C.output x

def DefinedOn (s : Scalar → ℂ) (U : Set ℂ) : Prop :=
  ∀ x ∈ U, C.safe s C.output x

/-- The circuit and scalar valuation are fixed throughout the domain. -/
def Represents (s : Scalar → ℂ) (U : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ x ∈ U, C.eval s x = some (f x)

theorem Represents.definedOn {s U f} (h : C.Represents s U f) : C.DefinedOn s U := by
  intro x hx
  have he := h x hx
  by_contra hs
  simp [eval, evalAt, hs] at he

theorem eval_eq_some_of_safe {s x} (h : C.safe s C.output x) :
    C.eval s x = some (C.value s C.output x) := by
  simp [eval, evalAt, h]

def ConstantOne (s : Scalar → ℂ) : Prop := ∀ a, s a = 1

def RepresentsConstantOne (s : Scalar → ℂ) (U : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ConstantOne s ∧ C.Represents s U f

noncomputable def gate (left right : Option ℂ) : Option ℂ :=
  open Classical in
  left.bind fun u => right.bind fun v =>
    if v ∈ slitPlane then some (exp u - log v) else none

theorem evalAt_input {s v x a} (h : C.dag.node v = .input a) :
    C.evalAt s v x = some x := by
  simp only [evalAt, ite_eq_left (C.safe_input h), C.value_input h]

theorem evalAt_scalar {s v x a} (h : C.dag.node v = .scalar a) :
    C.evalAt s v x = some (s a) := by
  simp only [evalAt, ite_eq_left (C.safe_scalar h), C.value_scalar h]

theorem evalAt_gate {s v x n} (h : C.dag.node v = .gate () n) :
    C.evalAt s v x =
      gate (C.evalAt s (C.dag.operand v (C.port v h 0)) x)
        (C.evalAt s (C.dag.operand v (C.port v h 1)) x) := by
  unfold evalAt
  rw [C.safe_gate h, C.value_gate h]
  by_cases hl : C.safe s (C.dag.operand v (C.port v h 0)) x
  · by_cases hr : C.safe s (C.dag.operand v (C.port v h 1)) x
    · by_cases hc : C.value s (C.dag.operand v (C.port v h 1)) x ∈ slitPlane <;>
        simp [gate, hl, hr, hc]
    · simp [gate, hl, hr]
  · simp [gate, hl]

theorem output_reachable : C.dag.Reachable C.output :=
  ⟨.root ⟨⟨0, by rw [C.singleOutput]; decide⟩, rfl⟩⟩

theorem operand_reachable {v : V} (h : C.dag.Reachable v) (i : C.dag.Port v) :
    C.dag.Reachable (C.dag.operand v i) :=
  h.elim fun p => ⟨.step p ⟨i, rfl⟩⟩

/-- An assignment need only obey the evaluation equations on the reachable
cone. Arbitrary assignments elsewhere give the same partial output. -/
theorem evalAt_eq_of_reachable {s x} (a : V → Option ℂ)
    (hin : ∀ v i, C.dag.Reachable v → C.dag.node v = .input i → a v = some x)
    (hscalar : ∀ v k, C.dag.Reachable v → C.dag.node v = .scalar k → a v = some (s k))
    (hgate : ∀ v n (h : C.dag.node v = .gate () n), C.dag.Reachable v →
      a v = gate (a (C.dag.operand v (C.port v h 0))) (a (C.dag.operand v (C.port v h 1))))
    (v : V) (hv : C.dag.Reachable v) : C.evalAt s v x = a v := by
  cases h : C.dag.node v with
  | input i => rw [C.evalAt_input h, hin v i hv h]
  | scalar k => rw [C.evalAt_scalar h, hscalar v k hv h]
  | gate label n =>
    cases label
    rw [C.evalAt_gate h, hgate v n h hv,
      evalAt_eq_of_reachable a hin hscalar hgate _ (C.operand_reachable hv (C.port v h 0)),
      evalAt_eq_of_reachable a hin hscalar hgate _ (C.operand_reachable hv (C.port v h 1))]
termination_by (C.dag.rank v).val
decreasing_by all_goals exact C.dag.operand_lt v _

theorem eval_eq_of_reachable {s x} (a : V → Option ℂ)
    (hin : ∀ v i, C.dag.Reachable v → C.dag.node v = .input i → a v = some x)
    (hscalar : ∀ v k, C.dag.Reachable v → C.dag.node v = .scalar k → a v = some (s k))
    (hgate : ∀ v n (h : C.dag.node v = .gate () n), C.dag.Reachable v →
      a v = gate (a (C.dag.operand v (C.port v h 0))) (a (C.dag.operand v (C.port v h 1)))) :
    C.eval s x = a C.output :=
  C.evalAt_eq_of_reachable a hin hscalar hgate C.output C.output_reachable

theorem analyticAt_value {s x} (v : V) (hx : C.safe s v x) :
    AnalyticAt ℂ (C.value s v) x := by
  cases h : C.dag.node v with
  | input i =>
    have he : C.value s v = id := by funext y; exact C.value_input h
    rw [he]
    exact analyticAt_id
  | scalar k =>
    have he : C.value s v = fun _ => s k := by funext y; exact C.value_scalar h
    rw [he]
    exact analyticAt_const
  | gate label n =>
    cases label
    have hg := (C.safe_gate h).mp hx
    have he : C.value s v = fun y =>
        exp (C.value s (C.dag.operand v (C.port v h 0)) y) -
        log (C.value s (C.dag.operand v (C.port v h 1)) y) := by
      funext y
      exact C.value_gate h
    rw [he]
    exact ((analyticAt_value _ hg.1).cexp').sub
      ((analyticAt_value _ hg.2.1).clog hg.2.2)
termination_by (C.dag.rank v).val
decreasing_by all_goals exact C.dag.operand_lt v _

theorem isOpen_safe (s : Scalar → ℂ) (v : V) : IsOpen {x | C.safe s v x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change C.safe s v x at hx
  cases h : C.dag.node v with
  | input i =>
    filter_upwards with y
    exact C.safe_input h
  | scalar k =>
    filter_upwards with y
    exact C.safe_scalar h
  | gate label n =>
    cases label
    have hg := (C.safe_gate h).mp hx
    filter_upwards [(isOpen_safe s (C.dag.operand v (C.port v h 0))).mem_nhds hg.1,
      (isOpen_safe s (C.dag.operand v (C.port v h 1))).mem_nhds hg.2.1,
      (C.analyticAt_value _ hg.2.1).continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds hg.2.2)]
        with y hy₀ hy₁ hy₂
    exact (C.safe_gate h).mpr ⟨hy₀, hy₁, hy₂⟩
termination_by (C.dag.rank v).val
decreasing_by all_goals exact C.dag.operand_lt v _

theorem safe_operand {s v x} (hx : C.safe s v x) (i : C.dag.Port v) :
    C.safe s (C.dag.operand v i) x := by
  cases h : C.dag.node v with
  | input a => have hi := i.isLt; simp [h, OperandNode.arity] at hi
  | scalar a => have hi := i.isLt; simp [h, OperandNode.arity] at hi
  | gate l n =>
    cases l
    have hn := C.binary v n h
    have hg := (C.safe_gate h).mp hx
    have hi := i.isLt
    simp only [h, OperandNode.arity, hn] at hi
    by_cases hz : i.val = 0
    · have eq : i = C.port v h 0 := Fin.ext hz
      rw [eq]
      exact hg.1
    · have eq : i = C.port v h 1 := Fin.ext (show i.val = 1 by omega)
      rw [eq]
      exact hg.2.1

theorem safe_of_reachable {s x v} (hx : C.safe s C.output x)
    (hv : C.dag.Reachable v) : C.safe s v x := by
  obtain ⟨p⟩ := hv
  induction p with
  | root j =>
    have eq : j.val = (⟨0, by rw [C.singleOutput]; decide⟩ : Fin C.dag.outputCount) := by
      apply Fin.ext
      have hj := j.val.isLt
      have hc := C.singleOutput
      omega
    simpa [← j.property, eq, output] using hx
  | step p i ih =>
    simpa only [i.property] using C.safe_operand ih i.val

/-- Safety at zero excludes a coordinate leaf at every reachable right port. -/
theorem right_not_input_of_safe_zero {s v n}
    (hzero : C.safe s C.output 0) (hv : C.dag.Reachable v)
    (h : C.dag.node v = .gate () n) (a : Unit) :
    C.dag.node (C.dag.operand v (C.port v h 1)) ≠ .input a := by
  intro hi
  have hr := ((C.safe_gate h).mp (C.safe_of_reachable hzero hv)).2.2
  rw [C.value_input hi] at hr
  simp at hr

/-- Equal exponentials give equal values at all reachable non-coordinate
vertices, provided the output is safe at zero. -/
theorem value_eq_of_exp_eq {s z w}
    (hzero : C.safe s C.output 0) (hexp : exp z = exp w)
    (v : V) (hv : C.dag.Reachable v)
    (hn : ∀ a, C.dag.node v ≠ .input a) :
    C.value s v z = C.value s v w := by
  cases h : C.dag.node v with
  | input a => exact (hn a h).elim
  | scalar a => rw [C.value_scalar h, C.value_scalar h]
  | gate g n =>
    cases g
    let left := C.dag.operand v (C.port v h 0)
    have hl : exp (C.value s left z) = exp (C.value s left w) := by
      by_cases hi : ∃ a, C.dag.node left = .input a
      · obtain ⟨a, ha⟩ := hi
        rw [C.value_input ha, C.value_input ha, hexp]
      · rw [value_eq_of_exp_eq hzero hexp left (C.operand_reachable hv (C.port v h 0))
          (fun a ha => hi ⟨a, ha⟩)]
    rw [C.value_gate h, C.value_gate h, hl,
      value_eq_of_exp_eq hzero hexp _ (C.operand_reachable hv (C.port v h 1))
        (C.right_not_input_of_safe_zero hzero hv h)]
termination_by (C.dag.rank v).val
decreasing_by all_goals exact C.dag.operand_lt v _

theorem evalAt_eq_of_exp_eq {s U z w v}
    (h : C.DefinedOn s U) (hzero : 0 ∈ U) (hz : z ∈ U) (hw : w ∈ U)
    (hexp : exp z = exp w) (hv : C.dag.Reachable v)
    (hn : ∀ a, C.dag.node v ≠ .input a) :
    C.evalAt s v z = C.evalAt s v w := by
  simp only [evalAt, ite_eq_left (C.safe_of_reachable (h z hz) hv),
    ite_eq_left (C.safe_of_reachable (h w hw) hv),
    C.value_eq_of_exp_eq (h 0 hzero) hexp v hv hn]

theorem value_im_eq_zero {s x} (hs : ConstantOne s) (hx : x.im = 0)
    (v : V) (hv : C.safe s v x) : (C.value s v x).im = 0 := by
  cases h : C.dag.node v with
  | input a => rw [C.value_input h]; exact hx
  | scalar a => simp [C.value_scalar h, hs a]
  | gate label n =>
    cases label
    have hg := (C.safe_gate h).mp hv
    have hleft := value_im_eq_zero hs hx _ hg.1
    have hright := value_im_eq_zero hs hx _ hg.2.1
    let r := C.value s (C.dag.operand v (C.port v h 1)) x
    have hr : 0 < r.re := by
      rcases mem_slitPlane_iff.mp hg.2.2 with hp | hp
      · exact hp
      · exact (hp hright).elim
    have hrReal : (r.re : ℂ) = r := Complex.ext rfl hright.symm
    have hlog : (log r).im = 0 := by
      rw [← hrReal, log_im, arg_ofReal_of_nonneg hr.le]
    rw [C.value_gate h]
    simp only [sub_im, exp_im, hleft, Real.sin_zero, mul_zero]
    change 0 - (log r).im = 0
    rw [hlog, sub_zero]
termination_by (C.dag.rank v).val
decreasing_by all_goals exact C.dag.operand_lt v _

theorem real_on_reachable {s x v} (hs : ConstantOne s) (hx : x.im = 0)
    (ho : C.safe s C.output x) (hv : C.dag.Reachable v) :
    ∃ z : ℂ, C.evalAt s v x = some z ∧ z.im = 0 := by
  have h := C.safe_of_reachable ho hv
  exact ⟨C.value s v x, by simp [evalAt, h], C.value_im_eq_zero hs hx v h⟩

theorem isOpen_defined (s : Scalar → ℂ) : IsOpen {x | C.safe s C.output x} :=
  C.isOpen_safe s C.output

theorem analyticOnNhd_output (s : Scalar → ℂ) :
    AnalyticOnNhd ℂ (C.value s C.output) {x | C.safe s C.output x} :=
  fun _ hx => C.analyticAt_value C.output hx

end EMLCircuit
end Incidence
