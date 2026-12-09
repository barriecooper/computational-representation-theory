module

public import CRT.Foundations.DAG.Syntax
public import CRT.Representations.Sections.Core
public import CRT.Representations.Sections.IntrinsicCost
public import Std.Sat.CNF.Sat
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Incidence.BooleanCircuit

/-- Operands are ports, so the two indices of a binary instruction may coincide. -/
inductive Node (I V : Type) where
  | input (i : I)
  | constant (b : Bool)
  | and (a b : V)
  | or (a b : V)
  | not (a : V)

def Node.operands : Node I V → List V
  | .input _ | .constant _ => []
  | .and a b | .or a b => [a, b]
  | .not a => [a]

def Node.eval (x : I → Bool) (s : V → Bool) : Node I V → Bool
  | .input i => x i
  | .constant b => b
  | .and a b => s a && s b
  | .or a b => s a || s b
  | .not a => !s a

def Node.isGate : Node I V → Bool
  | .input _ | .constant _ => false
  | _ => true

theorem Node.eval_congr (row : Node I V) (x : I → Bool) (s t : V → Bool)
    (h : ∀ u ∈ row.operands, s u = t u) : row.eval x s = row.eval x t := by
  cases row <;> simp_all [operands, eval]

/-- Storage indices and topological ranks are independent. Equal ranks are allowed. -/
structure Circuit (m n : Nat) where
  row : Fin n → Node (Fin m) (Fin n)
  output : Fin n
  rank : Fin n → Nat
  rankBound : Nat
  rank_lt (v : Fin n) : rank v < rankBound
  earlier (v u : Fin n) : u ∈ (row v).operands → rank u < rank v

namespace Circuit

variable (C : Circuit m n)

def Equations (x : Fin m → Bool) (s : Fin n → Bool) : Prop :=
  ∀ v, s v = (C.row v).eval x s

/-- A rank bucket contains every stored instruction of this rank, with operands intact. -/
def bucket (k : Nat) : List (Fin n) :=
  (List.finRange n).filter fun v => C.rank v == k

@[simp] theorem mem_bucket (k : Nat) (v : Fin n) : v ∈ C.bucket k ↔ C.rank v = k := by
  simp [bucket]

def step (x : Fin m → Bool) (s : Fin n → Bool) (v : Fin n) : Fin n → Bool :=
  let b := (C.row v).eval x s
  fun u => if u = v then b else s u

theorem fold_bucket (x : Fin m → Bool) (k : Nat) (s : Fin n → Bool)
    (vs : List (Fin n)) (hr : ∀ v ∈ vs, C.rank v = k) (u : Fin n) :
    vs.foldl (C.step x) s u =
      if u ∈ vs then (C.row u).eval x s else s u := by
  induction vs generalizing s with
  | nil => simp
  | cons v vs ih =>
    have hv := hr v (by simp)
    have htail : ∀ w ∈ vs, C.rank w = k := fun w hw => hr w (by simp [hw])
    rw [List.foldl_cons, ih _ htail]
    by_cases hu : u ∈ vs
    · have hru := htail u hu
      have he : (C.row u).eval x (C.step x s v) = (C.row u).eval x s := by
        apply Node.eval_congr
        intro w hw
        have h := C.earlier u w hw
        have hne : w ≠ v := by rintro rfl; omega
        simp [step, hne]
      simp [hu, he]
    · by_cases huv : u = v
      · subst u
        simp [hu, step]
      · simp [hu, huv, step]

/-- Run the rank buckets in increasing order. The state is a persistent table of updates. -/
def run (x : Fin m → Bool) : Nat → Fin n → Bool
  | 0 => fun _ => false
  | k + 1 => (C.bucket k).foldl (C.step x) (run x k)

theorem run_succ (x : Fin m → Bool) (k : Nat) (v : Fin n) :
    C.run x (k + 1) v =
      if C.rank v = k then (C.row v).eval x (C.run x k) else C.run x k v := by
  simp [run, C.fold_bucket x k _ _ (fun u hu => (C.mem_bucket k u).mp hu)]

theorem run_equations (x : Fin m → Bool) (k : Nat) (v : Fin n) (hv : C.rank v < k) :
    C.run x k v = (C.row v).eval x (C.run x k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have he : (C.row v).eval x (C.run x (k + 1)) = (C.row v).eval x (C.run x k) := by
      apply Node.eval_congr
      intro u hu
      have ht := C.earlier v u hu
      rw [C.run_succ]
      split
      · omega
      · rfl
    rw [he, C.run_succ]
    split
    · rfl
    · apply ih
      omega

def assignment (x : Fin m → Bool) : Fin n → Bool := C.run x C.rankBound

def outputValue (x : Fin m → Bool) : Bool := C.assignment x C.output

theorem assignment_equations (x : Fin m → Bool) : C.Equations x (C.assignment x) :=
  fun v => C.run_equations x _ v (C.rank_lt v)

theorem equations_unique {x : Fin m → Bool} {s t : Fin n → Bool}
    (hs : C.Equations x s) (ht : C.Equations x t) : s = t := by
  funext v
  induction h : C.rank v using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    rw [hs v, ht v]
    apply Node.eval_congr
    intro u hu
    exact ih (C.rank u) (h ▸ C.earlier v u hu) u rfl

theorem existsUnique_equations (x : Fin m → Bool) : ∃! s, C.Equations x s :=
  ⟨C.assignment x, C.assignment_equations x, fun _ h => C.equations_unique h (C.assignment_equations x)⟩

end Circuit

open Std.Sat

def unitClause (v : V) (b : Bool) : CNF.Clause V := CNF.Clause.empty.add v b

def Node.clauses (v : V) : Node I V → List (CNF.Clause V)
  | .input _ => []
  | .constant b => [unitClause v b]
  | .and a b => [(unitClause a false |>.add b false).add v true,
      (unitClause a true).add v false, (unitClause b true).add v false]
  | .or a b => [(unitClause a true |>.add b true).add v false,
      (unitClause a false).add v true, (unitClause b false).add v true]
  | .not a => [(unitClause a true).add v true, (unitClause a false).add v false]

/-- Input vertices with the same input index are tied by the explicit input relation below. -/
def Node.Holds (s : V → Bool) (v : V) : Node I V → Prop
  | .input _ => True
  | row => s v = row.eval (fun _ => false) s

theorem Node.clauses_correct (row : Node I V) (s : V → Bool) (v : V) :
    (row.clauses v).all (CNF.Clause.eval s) = true ↔ row.Holds s v := by
  cases row with
  | input i => simp [clauses, Holds]
  | constant b => cases b <;> cases h : s v <;> simp [clauses, Holds, unitClause, eval, h]
  | and a b =>
    cases ha : s a <;> cases hb : s b <;> cases hv : s v <;>
      simp [clauses, Holds, unitClause, eval, ha, hb, hv]
  | or a b =>
    cases ha : s a <;> cases hb : s b <;> cases hv : s v <;>
      simp [clauses, Holds, unitClause, eval, ha, hb, hv]
  | not a =>
    cases ha : s a <;> cases hv : s v <;> simp [clauses, Holds, unitClause, eval, ha, hv]


def Node.inputIndex : Node I V → Option I
  | .input i => some i
  | _ => none

namespace Circuit

variable (C : Circuit m n)

/-- A single representative per used input index keeps alias constraints linear in the rows. -/
def inputRep (i : Fin m) : Option (Fin n) :=
  (List.finRange n).find? fun v => (C.row v).inputIndex == some i

theorem inputRep_spec {i : Fin m} {v : Fin n} (h : C.inputRep i = some v) :
    C.row v = .input i := by
  have hf : ((C.row v).inputIndex == some i) = true :=
    List.find?_some (p := fun u : Fin n => (C.row u).inputIndex == some i) h
  have he : (C.row v).inputIndex = some i :=
    beq_iff_eq.mp hf
  cases hr : C.row v <;> simp_all [Node.inputIndex]

theorem inputRep_exists {i : Fin m} {v : Fin n} (h : C.row v = .input i) :
    ∃ u, C.inputRep i = some u := by
  cases he : C.inputRep i with
  | some u => exact ⟨u, rfl⟩
  | none =>
    have hn := List.find?_eq_none.mp he v (List.mem_finRange _)
    simp [h, Node.inputIndex] at hn

def readInput (s : Fin n → Bool) (i : Fin m) : Bool :=
  ((C.inputRep i).map s).getD false

def rowClauses (v : Fin n) : List (CNF.Clause (Fin n)) :=
  match C.row v with
  | .input i =>
    match C.inputRep i with
    | none => []
    | some u => [(unitClause v false).add u true, (unitClause u false).add v true]
  | row => row.clauses v

theorem rowClauses_correct (s : Fin n → Bool) (v : Fin n) :
    (C.rowClauses v).all (CNF.Clause.eval s) = true ↔
      s v = (C.row v).eval (C.readInput s) s := by
  have hc := (C.row v).clauses_correct s v
  cases h : C.row v with
  | input i =>
    obtain ⟨u, hu⟩ := C.inputRep_exists h
    cases hv : s v <;> cases hs : s u <;>
      simp [rowClauses, h, hu, readInput, Node.eval, unitClause, hv, hs]
  | constant | and | or | not =>
    simpa [rowClauses, h, Node.Holds, Node.eval] using hc

def emitted (C : Circuit m n) : List (CNF.Clause (Fin n)) :=
  unitClause C.output true :: (List.finRange n).flatMap C.rowClauses

def cnf : CNF (Fin n) := ⟨C.emitted.toArray⟩

/-- The declared variable universe includes unused input wires even if no clause mentions them. -/
theorem variable_count : Fintype.card (Fin n) = n := Fintype.card_fin n

theorem cnf_correct (s : Fin n → Bool) :
    C.cnf.Sat s ↔ C.Equations (C.readInput s) s ∧ s C.output = true := by
  simp only [cnf, CNF.Sat, CNF.eval, emitted, List.all_toArray, List.all_cons,
    unitClause, CNF.Clause.eval_add, CNF.Clause.eval_empty, Bool.or_false,
    beq_true, Bool.and_eq_true, List.all_flatMap]
  rw [List.all_eq_true]
  have he : (∀ v ∈ List.finRange n, (C.rowClauses v).all (CNF.Clause.eval s) = true) ↔
      C.Equations (C.readInput s) s := by
    simp only [List.mem_finRange, true_implies, rowClauses_correct, Equations]
  rw [he, and_comm]

/-- Unused input indices place no condition on an assignment. -/
def Agrees (x : Fin m → Bool) (s : Fin n → Bool) : Prop :=
  ∀ v i, C.row v = .input i → s v = x i

theorem equations_iff_readInput (x : Fin m → Bool) (s : Fin n → Bool) :
    C.Equations x s ↔ C.Equations (C.readInput s) s ∧ C.Agrees x s := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro v
      have hv := h v
      cases hr : C.row v with
      | input i =>
        obtain ⟨u, hu⟩ := C.inputRep_exists hr
        have he := h u
        simp [C.inputRep_spec hu, Node.eval] at he
        simpa [hr, Node.eval, readInput, hu, he] using hv
      | constant | and | or | not => simpa [hr, Node.eval] using hv
    · intro v i hr
      simpa [hr, Node.eval] using h v
  · rintro ⟨h, ha⟩ v
    have hv := h v
    cases hr : C.row v with
    | input i => simpa [hr, Node.eval] using ha v i hr
    | constant | and | or | not => simpa [hr, Node.eval] using hv

theorem fixedInput_correct (x : Fin m → Bool) (s : Fin n → Bool) :
    (C.cnf.Sat s ∧ C.Agrees x s) ↔ C.Equations x s ∧ s C.output = true := by
  rw [C.cnf_correct, C.equations_iff_readInput x s]
  tauto

theorem fixedInput_unique (x : Fin m → Bool) :
    (∃! s, C.cnf.Sat s ∧ C.Agrees x s) ↔ C.outputValue x = true := by
  constructor
  · rintro ⟨s, hs, _⟩
    obtain ⟨he, ho⟩ := (C.fixedInput_correct x s).mp hs
    rw [C.equations_unique he (C.assignment_equations x)] at ho
    exact ho
  · intro h
    refine ⟨C.assignment x, (C.fixedInput_correct x _).mpr ⟨C.assignment_equations x, h⟩, ?_⟩
    intro s hs
    exact C.equations_unique ((C.fixedInput_correct x s).mp hs).1 (C.assignment_equations x)

theorem fixedInput_exists (x : Fin m → Bool) :
    (∃ s, C.cnf.Sat s ∧ C.Agrees x s) ↔ C.outputValue x = true := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨he, ho⟩ := (C.fixedInput_correct x s).mp hs
    rw [C.equations_unique he (C.assignment_equations x)] at ho
    exact ho
  · intro h
    exact ((C.fixedInput_unique x).mpr h).exists

theorem equisatisfiable :
    (∃ s, C.cnf.Sat s) ↔ ∃ x, C.outputValue x = true := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨he, ho⟩ := (C.cnf_correct s).mp hs
    rw [C.equations_unique he (C.assignment_equations _)] at ho
    exact ⟨_, ho⟩
  · rintro ⟨x, hx⟩
    obtain ⟨s, hs, _⟩ := (C.fixedInput_unique x).mpr hx
    exact ⟨s, hs.1⟩

end Circuit

namespace Circuit

variable (C : Circuit m n)

def order : Nat → List (Fin n)
  | 0 => []
  | k + 1 => order k ++ C.bucket k

@[simp] theorem mem_order (k : Nat) (v : Fin n) : v ∈ C.order k ↔ C.rank v < k := by
  induction k with
  | zero => simp [order]
  | succ k ih =>
    simp only [order, List.mem_append, ih, mem_bucket]
    omega

theorem order_nodup (k : Nat) : (C.order k).Nodup := by
  induction k with
  | zero => simp [order]
  | succ k ih =>
    rw [order, List.nodup_append]
    exact ⟨ih, (List.nodup_finRange n).filter _, by
      intro v hv w hw he
      subst w
      have h₁ := (C.mem_order k v).mp hv
      have h₂ := (C.mem_bucket k v).mp hw
      omega⟩

theorem order_perm : (C.order C.rankBound).Perm (List.finRange n) :=
  List.perm_of_nodup_nodup_toFinset_eq (C.order_nodup _) (List.nodup_finRange n)
    (by ext v; simp [C.rank_lt])

def schedule : List (Fin n × Node (Fin m) (Fin n)) :=
  (C.order C.rankBound).map fun v => (v, C.row v)

def execute (C : Circuit m n) (x : Fin m → Bool) : Fin n → Bool :=
  C.schedule.foldl (fun s (v, row) =>
    let b := row.eval x s
    fun u => if u = v then b else s u)
    (fun _ => false)

theorem fold_order (x : Fin m → Bool) (k : Nat) :
    (C.order k).foldl (C.step x) (fun _ => false) = C.run x k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [order, List.foldl_append, ih, run]

theorem execute_correct (x : Fin m → Bool) : C.execute x = C.assignment x := by
  simp only [execute, schedule, List.foldl_map, assignment]
  exact C.fold_order x C.rankBound

def gateCount : Nat := (List.finRange n).countP fun v => (C.row v).isGate

theorem charged_execution_count :
    C.schedule.countP (fun r => r.2.isGate) = C.gateCount := by
  simp only [schedule, List.countP_map, gateCount]
  exact C.order_perm.countP_eq _

theorem rowClauses_lengths (v : Fin n) :
    (C.rowClauses v).length ≤ 3 ∧
      ((C.rowClauses v).map CNF.Clause.size).sum ≤ 7 := by
  cases h : C.row v with
  | input i =>
    cases hi : C.inputRep i <;> simp [rowClauses, h, hi, unitClause]
  | constant | and | or | not => simp [rowClauses, h, Node.clauses, unitClause]

theorem emitted_bounds :
    C.emitted.length ≤ 3 * n + 1 ∧
      (C.emitted.map CNF.Clause.size).sum ≤ 7 * n + 1 := by
  have h (vs : List (Fin n)) :
      (vs.flatMap C.rowClauses).length ≤ 3 * vs.length ∧
      ((vs.flatMap C.rowClauses).map CNF.Clause.size).sum ≤ 7 * vs.length := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      obtain ⟨hc, hl⟩ := C.rowClauses_lengths v
      obtain ⟨ihc, ihl⟩ := ih
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_append,
        List.sum_append]
      omega
  simpa [emitted, unitClause, Nat.add_comm 1] using h (List.finRange n)

end Circuit

/-- Inputs and constants are nullary producers. The two binary labels are AND and OR. -/
abbrev Label (m : Nat) := Fin m ⊕ (Bool ⊕ (Bool ⊕ Unit))

def Label.arity : Label m → Nat
  | .inl _ | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 3
  | .inr (.inr (.inr _)) => 2

def Node.label : Node (Fin m) V → Label m
  | .input i => .inl i
  | .constant b => .inr (.inl b)
  | .and .. => .inr (.inr (.inl false))
  | .or .. => .inr (.inr (.inl true))
  | .not .. => .inr (.inr (.inr ()))

def Node.ports (v : V) (row : Node (Fin m) V) : Fin row.label.arity → V :=
  fun i => (v :: row.operands)[i.val]'(by cases row <;> exact i.isLt)

def signature (m : Nat) : Signature :=
  ⟨Unit, Label m, inferInstance, inferInstance, Label.arity, fun _ _ => ()⟩

/-- The relation reads the output at port zero. Other ports are ordered operands. -/
def Label.accepts (x : Fin m → Bool) : (r : Label m) → (Fin r.arity → Bool) → Prop
  | .inl i, p => p ⟨0, by simp [arity]⟩ = x i
  | .inr (.inl b), p => p ⟨0, by simp [arity]⟩ = b
  | .inr (.inr (.inl false)), p => p ⟨0, by simp [arity]⟩ = (p ⟨1, by simp [arity]⟩ && p ⟨2, by simp [arity]⟩)
  | .inr (.inr (.inl true)), p => p ⟨0, by simp [arity]⟩ = (p ⟨1, by simp [arity]⟩ || p ⟨2, by simp [arity]⟩)
  | .inr (.inr (.inr _)), p => p ⟨0, by simp [arity]⟩ = !p ⟨1, by simp [arity]⟩

def model (x : Fin m → Bool) : Model (signature m) where
  Vertex _ := Bool
  Occurrence r := {p : Fin r.arity → Bool // r.accepts x p}
  port _ i p := p.val i

theorem Node.accepts_iff (row : Node (Fin m) V) (x : Fin m → Bool)
    (s : V → Bool) (v : V) :
    row.label.accepts x (fun i => s (row.ports v i)) ↔ s v = row.eval x s := by
  cases row <;> rfl

namespace Circuit

variable (C : Circuit m n)

def presentation : Presentation (signature m) where
  Vertex _ := Fin n
  Occurrence r := {v : Fin n // (C.row v).label = r}
  port _r i v := (C.row v.val).ports v.val (v.property.symm ▸ i)
  finiteVertex _ := inferInstanceAs (Finite (Fin n))
  finiteOccurrence _ := inferInstanceAs (Finite {_v : Fin n // _})

def toIncidence {x : Fin m → Bool} {s : Fin n → Bool} (h : C.Equations x s) :
    Assignment C.presentation (model x) where
  vertex _ := s
  occurrence r v :=
    ⟨fun i => s (C.presentation.port r i v), by
      obtain ⟨v, hv⟩ := v
      subst r
      exact (Node.accepts_iff _ _ _ _).mpr (h v)⟩
  port _ _ _ := rfl

def fromIncidence {x : Fin m → Bool} (a : Assignment C.presentation (model x)) :
    {s // C.Equations x s} :=
  ⟨a.vertex (), fun v => by
    let e : C.presentation.Occurrence (C.row v).label := ⟨v, rfl⟩
    have h := (a.occurrence _ e).property
    have he : (a.occurrence _ e).val = fun i => a.vertex () ((C.row v).ports v i) :=
      funext (fun i => (a.port _ i e).symm)
    rw [he] at h
    exact (Node.accepts_iff _ _ _ _).mp h⟩

def incidenceEquiv (x : Fin m → Bool) :
    {s // C.Equations x s} ≃ Assignment C.presentation (model x) where
  toFun s := C.toIncidence s.property
  invFun := C.fromIncidence
  left_inv _ := rfl
  right_inv a := by
    apply Hom.ext_components
    · funext s
      cases s
      rfl
    · funext r e
      apply Subtype.ext
      exact funext (fun i => a.port r i e)

@[simp] theorem incidence_wire (x : Fin m → Bool) (s : {s // C.Equations x s})
    (v : Fin n) : (C.incidenceEquiv x s).vertex () v = s.val v := rfl

@[simp] theorem incidence_occurrence (x : Fin m → Bool) (s : {s // C.Equations x s})
    (r : Label m) (v : C.presentation.Occurrence r) (i : Fin r.arity) :
    ((C.incidenceEquiv x s).occurrence r v).val i = s.val (C.presentation.port r i v) := rfl

def boundary : BoundarySpan (Fin m → Bool) Bool where
  State := Σ x : Fin m → Bool, Assignment C.presentation (model x)
  input s := s.1
  output s := s.2.vertex () C.output

def evaluationSection : C.boundary.Section id :=
  ⟨fun x => ⟨x, C.toIncidence (C.assignment_equations x)⟩, rfl⟩

@[simp] theorem evaluationSection_observe :
    C.evaluationSection.observe = C.outputValue := rfl

end Circuit

def witnessClass (m : Nat) : WitnessClass (Fin m → Bool) Bool where
  Template := Σ n, Circuit m n
  cost t := t.2.gateCount
  realizes t U f := ∀ x ∈ U, t.2.outputValue x = f x
  restrict hV h x hx := h x (hV hx)
  congr he h x hx := (h x hx).trans (he hx)


/-- Reindexing a ranked graph preserves all rows and ports. The enumeration is supplied
explicitly so an executable enumeration can be used. -/
def Node.map (f : V → W) : Node I V → Node I W
  | .input i => .input i
  | .constant b => .constant b
  | .and a b => .and (f a) (f b)
  | .or a b => .or (f a) (f b)
  | .not a => .not (f a)

@[simp] theorem Node.operands_map (f : V → W) (row : Node I V) :
    (row.map f).operands = row.operands.map f := by
  cases row <;> rfl

@[simp] theorem Node.eval_map (f : V → W) (row : Node I V) (x : I → Bool) (s : W → Bool) :
    (row.map f).eval x s = row.eval x (s ∘ f) := by
  cases row <;> rfl

def Circuit.reindex (e : V ≃ Fin n) (row : V → Node (Fin m) V)
    (output : V) (rank : V → Nat) (bound : Nat) (hr : ∀ v, rank v < bound)
    (he : ∀ v u, u ∈ (row v).operands → rank u < rank v) : Circuit m n where
  row v := (row (e.symm v)).map e
  output := e output
  rank v := rank (e.symm v)
  rankBound := bound
  rank_lt v := hr (e.symm v)
  earlier v u hu := by
    simp only [Node.operands_map, List.mem_map] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    simpa using he (e.symm v) w hw

inductive Gate where
  | and | or | not

def Gate.arity : Gate → Nat
  | .and | .or => 2
  | .not => 1

theorem gatePort_lt {g : Gate} {k p : Nat} (h : k = g.arity) (hp : p < g.arity) :
    p < (OperandNode.gate g k : OperandNode (Fin m) Bool Gate).arity := by
  simpa [OperandNode.arity, h] using hp

/-- Convert an OperandDAG row whose stated arity matches the Boolean gate label. -/
def decodeRow (node : OperandNode (Fin m) Bool Gate)
    (operand : Fin node.arity → V)
    (valid : ∀ g k, node = .gate g k → k = g.arity) : Node (Fin m) V :=
  match node with
  | .input i => .input i
  | .scalar b => .constant b
  | .gate .and k =>
    .and (operand ⟨0, gatePort_lt (valid .and k rfl) (by decide)⟩)
      (operand ⟨1, gatePort_lt (valid .and k rfl) (by decide)⟩)
  | .gate .or k =>
    .or (operand ⟨0, gatePort_lt (valid .or k rfl) (by decide)⟩)
      (operand ⟨1, gatePort_lt (valid .or k rfl) (by decide)⟩)
  | .gate .not k =>
    .not (operand ⟨0, gatePort_lt (valid .not k rfl) (by decide)⟩)

theorem decodeRow_operands (node : OperandNode (Fin m) Bool Gate)
    (operand : Fin node.arity → V)
    (valid : ∀ g k, node = .gate g k → k = g.arity) :
    (decodeRow node operand valid).operands = (List.finRange node.arity).map operand := by
  cases node with
  | input | scalar => rfl
  | gate g k =>
    have hk := valid g k rfl
    subst k
    cases g <;> rfl

def Circuit.ofOperandDAG [Fintype V] (D : OperandDAG V (Fin m) Bool Gate)
    (e : V ≃ Fin n) (one : D.outputCount = 1)
    (valid : ∀ v g k, D.node v = .gate g k → k = g.arity) : Circuit m n :=
  Circuit.reindex e (fun v => decodeRow (D.node v) (D.operand v) (valid v))
    (D.output ⟨0, by omega⟩) (fun v => (D.rank v).val) D.rankBound
    (fun v => (D.rank v).isLt) (by
      intro v u hu
      rw [decodeRow_operands, List.mem_map] at hu
      obtain ⟨i, _, rfl⟩ := hu
      exact D.operand_lt v i)


namespace Examples

/-- The shared version has a repeated port. The duplicate version computes NOT twice.
Both store an additional unused constant. -/
def sharing (duplicate : Bool) : Circuit 1 5 where
  row v := match v.val with
    | 0 => .and 1 (if duplicate then 2 else 1)
    | 1 => .not 3
    | 2 => if duplicate then .not 3 else .constant true
    | 3 => .input 0
    | _ => .constant false
  output := 0
  rank v := 4 - v.val
  rankBound := 5
  rank_lt _ := by omega
  earlier v u h := by
    cases duplicate <;> fin_cases v <;> fin_cases u <;> simp [Node.operands] at h <;> decide

theorem sharing_cost : (sharing false).gateCount = 2 ∧ (sharing true).gateCount = 3 := by
  decide

theorem sharing_observation (x : Fin 1 → Bool) :
    (sharing false).outputValue x = !x 0 ∧ (sharing true).outputValue x = !x 0 := by
  change ((!x 0 && !x 0) = !x 0) ∧ ((!x 0 && !x 0) = !x 0)
  cases x 0 <;> simp

theorem sharing_within :
    (witnessClass 1).Within Set.univ (fun x => !x 0) 2 :=
  ⟨⟨5, sharing false⟩, fun x _ => (sharing_observation x).1, by decide⟩

theorem sharing_restriction (b : Bool) :
    ((sharing false).evaluationSection.restrict (fun _ : Unit => fun _ : Fin 1 => b)).observe () =
      !b := by
  exact (sharing_observation (fun _ => b)).1

theorem sharing_satisfiable : ∃ s, (sharing false).cnf.Sat s :=
  (sharing false).equisatisfiable.mpr ⟨fun _ => false, (sharing_observation _).1⟩

def constantLeaf (b : Bool) : Circuit 0 2 where
  row v := if v.val = 0 then .constant b else .not 0
  output := 0
  rank v := v.val
  rankBound := 2
  rank_lt v := v.isLt
  earlier v u h := by fin_cases v <;> fin_cases u <;> simp [Node.operands] at h ; decide

theorem constantLeaf_unused_gate :
    (constantLeaf false).schedule.countP (fun r => r.2.isGate) = 1 ∧
      (constantLeaf false).assignment Fin.elim0 1 = true := by
  decide

theorem constantLeaf_false_unsat : ¬ ∃ s, (constantLeaf false).cnf.Sat s := by
  rw [Circuit.equisatisfiable]
  rintro ⟨x, hx⟩
  exact Bool.noConfusion hx

/-- Here two different stored vertices name the same input bit. -/
def contradiction : Circuit 1 4 where
  row v := match v.val with
    | 0 => .and 1 2
    | 1 | 3 => .input 0
    | _ => .not 3
  output := 0
  rank v := 3 - v.val
  rankBound := 4
  rank_lt _ := by omega
  earlier v u h := by fin_cases v <;> fin_cases u <;> simp [Node.operands] at h <;> decide

theorem contradiction_unsat : ¬ ∃ s, contradiction.cnf.Sat s := by
  rw [Circuit.equisatisfiable]
  rintro ⟨x, hx⟩
  have h₀ := contradiction.assignment_equations x (0 : Fin 4)
  have h₁ := contradiction.assignment_equations x (1 : Fin 4)
  have h₂ := contradiction.assignment_equations x (2 : Fin 4)
  have h₃ := contradiction.assignment_equations x (3 : Fin 4)
  change contradiction.assignment x 0 = true at hx
  change contradiction.assignment x 0 =
    (contradiction.assignment x 1 && contradiction.assignment x 2) at h₀
  change contradiction.assignment x 1 = x 0 at h₁
  change contradiction.assignment x 2 = !contradiction.assignment x 3 at h₂
  change contradiction.assignment x 3 = x 0 at h₃
  rw [h₀, h₁, h₂, h₃] at hx
  cases h : x 0 <;> simp [h] at hx

end Examples
end Incidence.BooleanCircuit
