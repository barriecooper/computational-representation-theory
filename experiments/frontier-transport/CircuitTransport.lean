import Incidence.BooleanCircuit
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import WritableTransport

namespace CircuitTransport

open Cslib.Circuits Cslib.Circuits.Boolean
open Incidence.BooleanCircuit

abbrev Gate := Op × List Nat

/-- Translate a single gate, retaining the order and multiplicity of its ports. -/
def gateRow (op : Op) (args : Fin (signature.Arity op) → Fin w) :
    Node (Fin n) (Fin w) :=
  match op with
  | .const b => .constant b
  | .not => .not (args 0)
  | .and => .and (args 0) (args 1)
  | .or => .or (args 0) (args 1)

theorem gateRow_operands (op : Op) (args : Fin (signature.Arity op) → Fin w) :
    ((gateRow op args : Node (Fin n) (Fin w)).operands) = List.ofFn args := by
  cases op <;> rfl

theorem gateRow_eval (op : Op) (args : Fin (signature.Arity op) → Fin w)
    (x : Fin n → Bool) (s : Fin w → Bool) :
    (gateRow op args).eval x s = interpretation op (fun a => s (args a)) := by
  cases op <;> rfl

variable {n : Nat} {gs : List Gate}

/-- Frontier's operand numbers embedded in the full finite wire range. -/
def operand (wf : Program.IsCodeFrom signature n 0 gs) (j : Fin gs.length)
    (a : Fin (signature.Arity gs[j].1)) : Fin (n + gs.length) :=
  have h := wf.getElem j.val j.isLt
  have ha : a.val < gs[j].2.length := h.1.symm ▸ a.isLt
  ⟨gs[j].2[a.val], by
    have hb := h.2 _ (List.getElem_mem ha)
    omega⟩

/-- The input prefix and stored gate suffix use the original Frontier wire numbers. -/
def row (wf : Program.IsCodeFrom signature n 0 gs) (v : Fin (n + gs.length)) :
    Node (Fin n) (Fin (n + gs.length)) :=
  if h : v.val < n then .input ⟨v.val, h⟩
  else
    let j : Fin gs.length := ⟨v.val - n, by omega⟩
    gateRow gs[j].1 (operand wf j)

theorem row_input (wf : Program.IsCodeFrom signature n 0 gs) (i : Fin n) :
    row wf (Fin.castAdd gs.length i) = .input i := by
  simp [row, i.isLt]

theorem row_gate (wf : Program.IsCodeFrom signature n 0 gs) (j : Fin gs.length) :
    row wf (Fin.natAdd n j) = gateRow gs[j].1 (operand wf j) := by
  unfold row
  rw [dite_eq_right (show ¬ (Fin.natAdd n j).val < n from
    Nat.not_lt.mpr (Nat.le_add_right n j.val))]
  let i : Fin gs.length := ⟨(Fin.natAdd n j).val - n, by
    have := j.isLt
    change n + j.val - n < gs.length
    omega⟩
  have hi : i = j := Fin.ext (by change n + j.val - n = j.val; omega)
  exact congrArg (fun k : Fin gs.length => gateRow gs[k].1 (operand wf k)) hi

theorem row_operand_numbers (wf : Program.IsCodeFrom signature n 0 gs) (j : Fin gs.length) :
    ((row wf (Fin.natAdd n j)).operands.map Fin.val) = gs[j].2 := by
  rw [row_gate, gateRow_operands, List.map_ofFn]
  apply List.ext_getElem
  · simpa using (wf.getElem j.val j.isLt).1.symm
  · intro i hi _
    simp only [List.getElem_ofFn]
    rfl

theorem row_fanIn_le_two (wf : Program.IsCodeFrom signature n 0 gs) (j : Fin gs.length) :
    (row wf (Fin.natAdd n j)).operands.length ≤ 2 := by
  rw [row_gate, gateRow_operands, List.length_ofFn]
  cases gs[j].1 <;> simp

theorem row_earlier (wf : Program.IsCodeFrom signature n 0 gs) (v u : Fin (n + gs.length))
    (hu : u ∈ (row wf v).operands) : u.val < v.val := by
  by_cases hv : v.val < n
  · simp [row, hv, Node.operands] at hu
  · let j : Fin gs.length := ⟨v.val - n, by omega⟩
    have ev : v = Fin.natAdd n j := Fin.ext (by simp [j]; omega)
    rw [ev, row_gate, gateRow_operands, List.mem_ofFn] at hu
    obtain ⟨a, rfl⟩ := hu
    have h := wf.getElem j.val j.isLt
    have ha : a.val < gs[j].2.length := h.1.symm ▸ a.isLt
    have hb := h.2 _ (List.getElem_mem ha)
    rw [ev]
    change gs[j].2[a.val] < n + j.val
    simpa only [Nat.add_zero] using hb

def transport (wf : Program.IsCodeFrom signature n 0 gs) (out : Nat)
    (hout : out < n + gs.length) : Incidence.BooleanCircuit.Circuit n (n + gs.length) where
  row := row wf
  output := ⟨out, hout⟩
  rank := Fin.val
  rankBound := n + gs.length
  rank_lt := Fin.isLt
  earlier := row_earlier wf

/-- Frontier's full evaluation trace solves the local row equations. -/
theorem trace_equations (wf : Program.IsCodeFrom signature n 0 gs) (out : Nat)
    (hout : out < n + gs.length) (x : Fin n → Bool) :
    (transport wf out hout).Equations x (fun v => evalOutput (List.ofFn x) gs v.val) := by
  intro v
  change evalOutput (List.ofFn x) gs v.val = (row wf v).eval x _
  by_cases hv : v.val < n
  · let i : Fin n := ⟨v.val, hv⟩
    have ev : v = Fin.castAdd gs.length i := Fin.ext rfl
    rw [ev, row_input]
    have hi : i.val < (List.ofFn x).length := by simp
    simpa [evalOutput, Node.eval, List.getD_eq_getElem _ _ hi] using
      getD_evalCode_of_lt interpretation false (List.ofFn x) gs hi
  · let j : Fin gs.length := ⟨v.val - n, by omega⟩
    have ev : v = Fin.natAdd n j := Fin.ext (by simp [j]; omega)
    rw [ev, row_gate, gateRow_eval]
    have hcode : Program.IsCodeFrom signature (List.ofFn x).length 0 gs := by simpa using wf
    have hj : gs[j.val]? = some gs[j] := List.getElem?_eq_getElem j.isLt
    have he := getD_evalCode interpretation false (List.ofFn x) hcode hj
    simp only [List.length_ofFn] at he
    rw [show evalOutput (List.ofFn x) gs (Fin.natAdd n j).val =
      (evalCode interpretation false (List.ofFn x) gs).getD (n + j.val) false from rfl, he]
    congr 1
    funext a
    have ha : a.val < gs[j].2.length := (wf.getElem j.val j.isLt).1.symm ▸ a.isLt
    rw [List.getElem?_eq_getElem ha]
    rfl

theorem assignment_eq (wf : Program.IsCodeFrom signature n 0 gs) (out : Nat)
    (hout : out < n + gs.length) (x : Fin n → Bool) (v : Fin (n + gs.length)) :
    (transport wf out hout).assignment x v = evalOutput (List.ofFn x) gs v.val :=
  congrFun ((transport wf out hout).equations_unique
    ((transport wf out hout).assignment_equations x) (trace_equations wf out hout x)) v

theorem output_eq (wf : Program.IsCodeFrom signature n 0 gs) (out : Nat)
    (hout : out < n + gs.length) (x : Fin n → Bool) :
    (transport wf out hout).outputValue x = evalOutput (List.ofFn x) gs out :=
  assignment_eq wf out hout x ⟨out, hout⟩


/-- The local incidence equivalence sends the checked evaluation to the same wire values. -/
theorem incidence_eq (wf : Program.IsCodeFrom signature n 0 gs) (out : Nat)
    (hout : out < n + gs.length) (x : Fin n → Bool) (v : Fin (n + gs.length)) :
    let c := transport wf out hout
    (c.incidenceEquiv x ⟨c.assignment x, c.assignment_equations x⟩).vertex () v =
      evalOutput (List.ofFn x) gs v.val :=
  assignment_eq wf out hout x v

private def controlGates : List Gate := [(.and, [0, 0]), (.not, [1]), (.or, [1, 2])]

theorem controls :
    let wf : Program.IsCodeFrom signature 1 0 controlGates := by decide
    let c := transport wf 2 (by decide)
    c.row 1 = .and 0 0 ∧ c.row 2 = .not 1 ∧ c.row 3 = .or 1 2 ∧
      c.outputValue (fun _ => false) = true ∧
      (transport wf 3 (by decide)).outputValue (fun _ => true) = true ∧
      (transport wf 0 (by decide)).outputValue (fun _ => true) = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem zero_input_control :
    let gs : List Gate := [(.const true, []), (.not, [0])]
    let wf : Program.IsCodeFrom signature 0 0 gs := by decide
    (transport wf 0 (by decide)).outputValue Fin.elim0 = true := by
  decide

theorem invalid_controls :
    ¬ Program.IsCodeFrom signature 1 0 ([ (.not, [1]) ] : List Gate) ∧
      ¬ Program.IsCodeFrom signature 1 0 ([ (.not, [2]), (.const true, []) ] : List Gate) ∧
      ¬ Program.IsCodeFrom signature 1 0 ([ (.and, [0]) ] : List Gate) ∧
      ¬ (4 < 1 + controlGates.length) := by
  decide

open Cslib.Circuits.Boolean.Tableau
open Incidence.BoundedTM0

/-- The circuit depends only on the input length, table and fuel. -/
noncomputable def machineCircuit (m : Table q 2) (n f : Nat) :
    Incidence.BooleanCircuit.Circuit n
      (n + (gates (WritableTransport.machine m f) n (2 * n + f + 3)).length) :=
  transport (isCodeFrom_gates _ _ _) (outWire 1 (WritableTransport.Control q f) n (2 * n + f + 3))
    (by
      simpa [gates] using
        outWire_lt (k := 1) (State := WritableTransport.Control q f) n (2 * n + f + 3))

theorem machine_accepts_iff_legal (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    (machineCircuit m n f).outputValue x = true ↔
      ∃ t events, Legal m (initial (WritableTransport.encode (List.ofFn x))) events t ∧
        events.length ≤ f ∧ status m t = .accepted := by
  unfold machineCircuit
  rw [output_eq]
  have h := WritableTransport.tableau_accepts_iff_legal m (List.ofFn x) f
  have ht : WritableTransport.horizon (List.ofFn x) f = 2 * n + f + 3 := by
    simp only [WritableTransport.horizon, WritableTransport.initTime, List.length_ofFn]
    omega
  simpa only [ht, List.length_ofFn] using h

theorem machine_accepts_list_iff_legal (m : Table q 2) (x : List Bool) (f : Nat) :
    (machineCircuit m x.length f).outputValue (fun i => x[i.val]) = true ↔
      ∃ t events, Legal m (initial (WritableTransport.encode x)) events t ∧
        events.length ≤ f ∧ status m t = .accepted := by
  simpa only [List.ofFn_getElem] using
    machine_accepts_iff_legal m x.length f (fun i => x[i.val])

/-- This counts all upstream gate entries, including constants and unused gates. -/
theorem machine_stored_gates (m : Table q 2) (n f : Nat) :
    (gates (WritableTransport.machine m f) n (2 * n + f + 3)).length =
      2 + (2 * n + f + 3 + 1) * blockSize 1 (WritableTransport.Control q f) (2 * n + f + 3) := by
  simp [gates, numGates]

theorem one_tape_blockSize (State : Type) [Fintype State] (T : Nat) :
    let S := Fintype.card State
    blockSize 1 State T =
      94 * (2 * T + 1) + (18 * S + (S + 14) * (9 * S + 1)) + 16 * (S + 5) := by
  have sign : Fintype.card _root_.SignType = 3 := by decide
  have attr : Fintype.card (Attr 1 State) = Fintype.card State + 14 := by
    rw [← Fintype.card_congr (Attr.proxyTypeEquiv 1 State)]
    simp [sign]
  have sit : numSit 1 State = 9 * Fintype.card State := by
    simp [numSit, Turing.MultiTapeTM.Situation]
    omega
  simp only [blockSize, colStart, globStart, gfStart, globWidth, gfWidth, colWidth, scanWidth,
    numCols, attr, sit, Fintype.card_option]
  ring

theorem machine_stored_gates_exact (m : Table q 2) (n f : Nat) :
    let T := 2 * n + f + 3
    let S := (q + 1) * (f + 1) + 2
    (gates (WritableTransport.machine m f) n T).length =
      2 + (T + 1) * (94 * (2 * T + 1) + (18 * S + (S + 14) * (9 * S + 1)) +
        16 * (S + 5)) := by
  dsimp only
  rw [machine_stored_gates, one_tape_blockSize, WritableTransport.control_card]

#print axioms gateRow
#print axioms operand
#print axioms row
#print axioms gateRow_operands
#print axioms gateRow_eval
#print axioms row_input
#print axioms row_gate
#print axioms row_operand_numbers
#print axioms row_fanIn_le_two
#print axioms row_earlier
#print axioms transport
#print axioms trace_equations
#print axioms assignment_eq
#print axioms output_eq
#print axioms incidence_eq
#print axioms controls
#print axioms zero_input_control
#print axioms invalid_controls
#print axioms machineCircuit
#print axioms machine_accepts_iff_legal
#print axioms machine_accepts_list_iff_legal
#print axioms machine_stored_gates
#print axioms one_tape_blockSize
#print axioms machine_stored_gates_exact
#print axioms isCodeFrom_gates
#print axioms outWire_lt
#print axioms Program.IsCodeFrom.getElem
#print axioms getD_evalCode_of_lt
#print axioms getD_evalCode
#print axioms evalOutput_gates

end CircuitTransport
