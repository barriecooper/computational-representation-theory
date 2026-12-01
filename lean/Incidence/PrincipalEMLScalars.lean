module

public import Incidence.PrincipalEMLArithmetic

@[expose] public section

namespace Incidence.EMLCircuit

open Complex

/-- A circuit with no coordinate vertices, including outside the output cone. -/
def Closed {V : Type} [Fintype V] (C : EMLCircuit V Unit) : Prop :=
  ∀ v, C.dag.node v ≠ .input ()

theorem Closed.extend {V : Type} [Fintype V] {C : EMLCircuit V Unit}
    (h : C.Closed) {n : Nat} (F : Fragment V n) : (F.extend C).Closed := by
  rintro (v | j) hv
  · exact h v hv
  · cases hv

def scalarOne : Unit → ℂ := fun _ => 1

theorem scalarOne_constantOne : ConstantOne scalarOne := fun _ => rfl

/-- The only leaf used by the closed scalar constructions. -/
def oneCircuit : EMLCircuit Unit Unit where
  dag :=
    { rankBound := 1
      rank := fun _ => 0
      node := fun _ => .scalar ()
      operand := fun _ i => Fin.elim0 i
      operand_lt := fun _ i => Fin.elim0 i
      outputCount := 1
      output := fun _ => () }
  binary := by intro v n h; cases h
  singleOutput := rfl

private theorem oneCircuit_closed : oneCircuit.Closed := by
  intro v h
  cases h

private theorem oneCircuit_eval (x : ℂ) : oneCircuit.evalAt scalarOne () x = some 1 :=
  oneCircuit.evalAt_scalar rfl

/-- The rows share the one leaf and the gate computing e. The three-gate
logarithm is used at rows 4–6, 10–12 and 17–19. Rows 13–16 shift two by one. -/
def scalarBootstrapFragment {V : Type} (one : V) : Fragment V 20 :=
  Fragment.ofTable (fun j i =>
    let o : V ⊕ Nat := .inl one
    let g : Nat → V ⊕ Nat := Sum.inr
    let row := match j with
      | 0 => (o, o)
      | 1 => (g 0, o)
      | 2 => (o, g 1)
      | 3 => (o, g 0)
      | 4 => (o, g 3)
      | 5 => (g 4, o)
      | 6 => (o, g 5)
      | 7 => (g 6, g 0)
      | 8 => (g 7, o)
      | 9 => (o, g 8)
      | 10 => (o, g 9)
      | 11 => (g 10, o)
      | 12 => (o, g 11)
      | 13 => (g 9, o)
      | 14 => (g 2, g 13)
      | 15 => (g 14, o)
      | 16 => (g 12, g 15)
      | 17 => (o, g 16)
      | 18 => (g 17, o)
      | _ => (o, g 18)
    if i = 0 then row.1 else row.2)
    (by
      intro j i k h
      have hj := j.isLt
      interval_cases j.val <;> fin_cases i <;> simp_all <;> omega)
    (.inr 19)

def scalarBootstrap := (scalarBootstrapFragment ()).extend oneCircuit

theorem scalarBootstrap_closed : scalarBootstrap.Closed :=
  oneCircuit_closed.extend _

theorem scalarBootstrap_stored : scalarBootstrap.dag.storedGateCount = 20 := by
  rw [scalarBootstrap, Fragment.storedGateCount_extend]
  have h : IsEmpty oneCircuit.dag.Gate := ⟨by rintro ⟨v, hv⟩; cases hv⟩
  let := h
  simp [OperandDAG.storedGateCount]

private theorem gate_real (a : ℝ) {b : ℝ} (hb : 0 < b) :
    gate (some (a : ℂ)) (some (b : ℂ)) = some ((Real.exp a - Real.log b : ℝ) : ℂ) := by
  have hs : (b : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simpa using hb))
  simp [gate, hs, ofReal_log hb.le]

private theorem gate_real_one (a : ℝ) :
    gate (some (a : ℂ)) (some 1) = some (Real.exp a : ℂ) := by
  simpa using gate_real a Real.zero_lt_one

private theorem gate_real_exp (a b : ℝ) :
    gate (some (a : ℂ)) (some (Real.exp b : ℂ)) = some ((Real.exp a - b : ℝ) : ℂ) := by
  simpa using gate_real a (Real.exp_pos b)

private theorem bootstrap_old (x : ℂ) : scalarBootstrap.evalAt scalarOne (.inl ()) x = some 1 :=
  ((scalarBootstrapFragment ()).evalAt_old oneCircuit scalarOne x ()).trans (oneCircuit_eval x)

/-- All five designated bootstrap wires can also be added above an existing
one wire. The same fragment keeps every old node and operand edge. -/
theorem scalarBootstrapFragment_values {V : Type} [Fintype V]
    (C : EMLCircuit V Unit) (one : V) (s : Unit → ℂ) (x : ℂ)
    (ho : C.evalAt s one x = some 1) :
    let D := (scalarBootstrapFragment one).extend C
    D.evalAt s (.inr 2) x = some 0 ∧
    D.evalAt s (.inr 9) x = some 2 ∧
    D.evalAt s (.inr 12) x = some (log 2) ∧
    D.evalAt s (.inr 16) x = some 3 ∧
    D.evalAt s (.inr 19) x = some (log 3) := by
  let F := scalarBootstrapFragment one
  let D := F.extend C
  have step (j : Fin 20) {l r : V ⊕ Fin 20} {a b : ℂ}
      (hl : F.target j 0 = l) (hr : F.target j 1 = r)
      (ha : D.evalAt s l x = some a) (hb : D.evalAt s r x = some b) :
      D.evalAt s (.inr j) x = gate (some a) (some b) := by
    dsimp only [D] at ha hb ⊢
    rw [F.evalAt_new, hl, hr, ha, hb]
  let e := Real.exp 1
  have ht : 0 < e - 1 := sub_pos.mpr (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr zero_lt_one)
  have o := (F.evalAt_old C s x one).trans ho
  have h0 : D.evalAt s (.inr 0) x = some (e : ℂ) :=
    (step 0 rfl rfl o o).trans (by simpa only [e, ofReal_one] using gate_real_one 1)
  have h1 := (step 1 rfl rfl h0 o).trans (gate_real_one e)
  have h2 : D.evalAt s (.inr 2) x = some 0 :=
    (step 2 rfl rfl o h1).trans (by simpa [e] using gate_real_exp 1 e)
  have h3 : D.evalAt s (.inr 3) x = some ((e - 1 : ℝ) : ℂ) := (step 3 rfl rfl o h0).trans (by
    simpa [e] using gate_real_exp 1 1)
  have h4 := (step 4 rfl rfl o h3).trans (by
    simpa only [ofReal_one] using gate_real 1 ht)
  have h5 := (step 5 rfl rfl h4 o).trans (gate_real_one _)
  have h6 : D.evalAt s (.inr 6) x = some (Real.log (e - 1) : ℂ) :=
    (step 6 rfl rfl o h5).trans (by
      simpa [e] using gate_real_exp 1 (e - Real.log (e - 1)))
  have h7 : D.evalAt s (.inr 7) x = some ((e - 2 : ℝ) : ℂ) :=
    (step 7 rfl rfl h6 h0).trans (by
      rw [gate_real_exp, Real.exp_log ht]
      congr 2
      ring)
  have h8 := (step 8 rfl rfl h7 o).trans (gate_real_one _)
  have h9 : D.evalAt s (.inr 9) x = some (2 : ℂ) :=
    (step 9 rfl rfl o h8).trans (by
      simpa [e] using gate_real_exp 1 (e - 2))
  have h10 := (step 10 rfl rfl o h9).trans (by
    simpa only [ofReal_one, ofReal_ofNat] using gate_real 1 (show (0 : ℝ) < 2 by norm_num))
  have h11 := (step 11 rfl rfl h10 o).trans (gate_real_one _)
  have h12 : D.evalAt s (.inr 12) x = some (Real.log 2 : ℂ) :=
    (step 12 rfl rfl o h11).trans (by
      simpa using gate_real_exp 1 (Real.exp 1 - Real.log 2))
  have h13 : D.evalAt s (.inr 13) x = some (Real.exp 2 : ℂ) :=
    (step 13 rfl rfl h9 o).trans (by
      simpa only [ofReal_ofNat] using gate_real_one 2)
  have h14 : D.evalAt s (.inr 14) x = some ((-1 : ℝ) : ℂ) :=
    (step 14 rfl rfl h2 h13).trans (by
      have h := gate_real_exp 0 2
      norm_num only [Real.exp_zero, show (1 : ℝ) - 2 = -1 by norm_num, ofReal_zero] at h
      exact h)
  have h15 := (step 15 rfl rfl h14 o).trans (gate_real_one _)
  have h16 : D.evalAt s (.inr 16) x = some (3 : ℂ) :=
    (step 16 rfl rfl h12 h15).trans (by
      rw [gate_real_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num)
  have h17 := (step 17 rfl rfl o h16).trans (by
    simpa only [ofReal_one, ofReal_ofNat] using gate_real 1 (show (0 : ℝ) < 3 by norm_num))
  have h18 := (step 18 rfl rfl h17 o).trans (gate_real_one _)
  have h19 : D.evalAt s (.inr 19) x = some (Real.log 3 : ℂ) :=
    (step 19 rfl rfl o h18).trans (by
      simpa using gate_real_exp 1 (Real.exp 1 - Real.log 3))
  exact ⟨h2, h9, by simpa [ofReal_log (by norm_num : (0 : ℝ) ≤ 2)] using h12,
    h16, by simpa [ofReal_log (by norm_num : (0 : ℝ) ≤ 3)] using h19⟩


theorem scalarBootstrap_values (x : ℂ) :
    scalarBootstrap.evalAt scalarOne (.inr 2) x = some 0 ∧
    scalarBootstrap.evalAt scalarOne (.inr 9) x = some 2 ∧
    scalarBootstrap.evalAt scalarOne (.inr 12) x = some (log 2) ∧
    scalarBootstrap.evalAt scalarOne (.inr 16) x = some 3 ∧
    scalarBootstrap.evalAt scalarOne (.inr 19) x = some (log 3) :=
  scalarBootstrapFragment_values oneCircuit () scalarOne x (oneCircuit_eval x)

/-- A shared circuit with wires for the integers 1 through n + 1. Each
successor appends just four gates and retains every preceding producer. -/
structure IntegerBank (n : Nat) where
  Vertex : Type
  finite : Fintype Vertex
  circuit : @EMLCircuit Vertex Unit finite
  zero : Vertex
  logTwo : Vertex
  logThree : Vertex
  integer : Fin (n + 1) → Vertex
  closed : circuit.Closed
  stored : circuit.dag.storedGateCount = 20 + 4 * (n - 2)
  zero_eval : ∀ x, circuit.evalAt scalarOne zero x = some 0
  logTwo_eval : ∀ x, circuit.evalAt scalarOne logTwo x = some (log 2)
  logThree_eval : ∀ x, circuit.evalAt scalarOne logThree x = some (log 3)
  integer_eval : ∀ i x, circuit.evalAt scalarOne (integer i) x = some ((i.val : ℂ) + 1)

attribute [instance] IntegerBank.finite

def IntegerBank.start (n : Nat) (hn : n ≤ 2) : IntegerBank n where
  Vertex := Unit ⊕ Fin 20
  finite := inferInstance
  circuit := scalarBootstrap
  zero := .inr 2
  logTwo := .inr 12
  logThree := .inr 19
  integer := fun i =>
    if i.val = 0 then .inl () else if i.val = 1 then .inr 9 else .inr 16
  closed := scalarBootstrap_closed
  stored := by rw [Nat.sub_eq_zero_of_le hn]; exact scalarBootstrap_stored
  zero_eval x := (scalarBootstrap_values x).1
  logTwo_eval x := (scalarBootstrap_values x).2.2.1
  logThree_eval x := (scalarBootstrap_values x).2.2.2.2
  integer_eval i x := by
    have hi : i.val ≤ 2 := by omega
    interval_cases i.val
    · simpa [*] using bootstrap_old x
    · norm_num [*]
      exact (scalarBootstrap_values x).2.1
    · norm_num [*]
      exact (scalarBootstrap_values x).2.2.2.1

theorem IntegerBank.one_eval {n : Nat} (B : IntegerBank n) (x : ℂ) :
    B.circuit.evalAt scalarOne (B.integer 0) x = some 1 := by
  simpa using B.integer_eval 0 x

def IntegerBank.successorFragment {n : Nat} (B : IntegerBank n) : Fragment B.Vertex 4 :=
  shiftFragment (B.integer (Fin.last n)) B.zero B.logTwo (B.integer 0)

private theorem IntegerBank.successor_eval {n : Nat} (B : IntegerBank n) (x : ℂ) :
    ((B.successorFragment).extend B.circuit).eval scalarOne x = some ((n : ℂ) + 1 + 1) := by
  have h := shift_represents B.circuit scalarOne Set.univ
    (B.integer (Fin.last n)) B.zero B.logTwo (B.integer 0)
    (fun _ => (n : ℂ) + 1) (a := 1) (b := 2) (by norm_num) (by norm_num)
    (fun y _ => ⟨B.integer_eval (Fin.last n) y, by simp [Real.pi_pos]⟩)
    (fun y _ => by simpa using B.zero_eval y)
    (fun y _ => by simpa using B.logTwo_eval y) (fun y _ => B.one_eval y)
    x (Set.mem_univ x)
  norm_num at h
  exact h

def IntegerBank.succ {n : Nat} (B : IntegerBank n) (hn : 2 ≤ n) : IntegerBank (n + 1) where
  Vertex := B.Vertex ⊕ Fin 4
  finite := inferInstance
  circuit := B.successorFragment.extend B.circuit
  zero := .inl B.zero
  logTwo := .inl B.logTwo
  logThree := .inl B.logThree
  integer := Fin.lastCases (.inr 3) (fun i => .inl (B.integer i))
  closed := B.closed.extend _
  stored := by rw [Fragment.storedGateCount_extend, B.stored]; omega
  zero_eval x := by simpa using B.zero_eval x
  logTwo_eval x := by simpa using B.logTwo_eval x
  logThree_eval x := by simpa using B.logThree_eval x
  integer_eval i x := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have he := B.successor_eval x
      change (B.successorFragment.extend B.circuit).evalAt scalarOne (.inr 3) x = _ at he
      simpa [Nat.cast_succ] using he
    · simpa using B.integer_eval j x

theorem IntegerBank.succ_evalAt_old {n : Nat} (B : IntegerBank n) (hn : 2 ≤ n)
    (v : B.Vertex) (x : ℂ) :
    (B.succ hn).circuit.evalAt scalarOne (.inl v) x = B.circuit.evalAt scalarOne v x :=
  B.successorFragment.evalAt_old B.circuit scalarOne x v

def positiveIntegers : (n : Nat) → IntegerBank n
  | 0 => IntegerBank.start 0 (by decide)
  | 1 => IntegerBank.start 1 (by decide)
  | 2 => IntegerBank.start 2 (by decide)
  | n + 3 => (positiveIntegers (n + 2)).succ (by omega)

/-- Designate the last integer wire as output without appending a gate. -/
def positiveInteger (n : Nat) :=
  let B := positiveIntegers n
  let F : Fragment B.Vertex 0 :=
    ⟨fun j => Fin.elim0 j, .inl (B.integer (Fin.last n))⟩
  F.extend B.circuit

theorem positiveInteger_represents (n : Nat) :
    (positiveInteger n).RepresentsConstantOne scalarOne Set.univ (fun _ => (n : ℂ) + 1) := by
  refine ⟨scalarOne_constantOne, fun x _ => ?_⟩
  rw [positiveInteger, Fragment.eval_output, Fragment.evalAt_old]
  exact (positiveIntegers n).integer_eval (Fin.last n) x

theorem positiveInteger_closed (n : Nat) : (positiveInteger n).Closed :=
  (positiveIntegers n).closed.extend _

theorem positiveInteger_stored (n : Nat) :
    (positiveInteger n).dag.storedGateCount = 20 + 4 * (n - 2) := by
  rw [positiveInteger, Fragment.storedGateCount_extend, Nat.add_zero, (positiveIntegers n).stored]

namespace IntegerBank

section Quotient

variable {n : Nat} (B : IntegerBank n) (i j : Fin (n + 1))

def numeratorLog := logFragment (B.integer i) (B.integer 0)
def denominatorLog :=
  logFragment (V := B.Vertex ⊕ Fin 3) (.inl (B.integer j)) (.inl (B.integer 0))

def quotientLogs :=
  (denominatorLog B j).extend ((numeratorLog B i).extend B.circuit)

def logDifference :=
  shiftedSubtraction (quotientLogs B i j) (.inl (.inr 2)) (.inr 2)
    (.inl (.inl B.zero)) (.inl (.inl B.logThree)) (.inl (.inl (B.integer 0)))

/-- Exponentiate the difference of the logs of two existing positive integer
wires. Both logarithms read the same bank, retaining its sharing. -/
def quotient :=
  (exponentialFragment (.inr 3) (.inl (.inl (.inl (.inl (.inl (.inl (B.integer 0)))))))).extend
    (logDifference B i j)

theorem quotient_closed : (B.quotient i j).Closed := by
  unfold quotient logDifference shiftedSubtraction subtractionCircuit quotientLogs
  exact ((((((B.closed.extend _).extend _).extend _).extend _).extend _).extend _).extend _

theorem quotient_increment :
    (B.quotient i j).dag.storedGateCount = B.circuit.dag.storedGateCount + 20 := by
  unfold quotient logDifference quotientLogs
  rw [Fragment.storedGateCount_extend, shiftedSubtraction_stored,
    Fragment.storedGateCount_extend, Fragment.storedGateCount_extend]

theorem quotient_stored :
    (B.quotient i j).dag.storedGateCount = 40 + 4 * (n - 2) := by
  rw [quotient_increment, B.stored]
  omega

private theorem integer_slit (k : Nat) : (k : ℂ) + 1 ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (by simp; positivity))

private theorem integer_log_im (k : Nat) : (log ((k : ℂ) + 1)).im = 0 := by
  have h : ((k : ℝ) + 1 : ℝ) ≥ 0 := by positivity
  rw [← show (((k : ℝ) + 1 : ℝ) : ℂ) = (k : ℂ) + 1 by push_cast; rfl, ← ofReal_log h]
  rfl

private theorem integer_log_re_nonneg (k : Nat) : 0 ≤ (log ((k : ℂ) + 1)).re := by
  have h : ((k : ℝ) + 1 : ℝ) ≥ 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
  rw [← show (((k : ℝ) + 1 : ℝ) : ℂ) = (k : ℂ) + 1 by push_cast; rfl,
    ← ofReal_log (zero_le_one.trans h)]
  exact Real.log_nonneg h

theorem quotient_represents :
    (B.quotient i j).RepresentsConstantOne scalarOne Set.univ
      (fun _ => ((i.val : ℂ) + 1) / ((j.val : ℂ) + 1)) := by
  let A := log ((i.val : ℂ) + 1)
  let D := log ((j.val : ℂ) + 1)
  have hA : ∀ x, ((numeratorLog B i).extend B.circuit).evalAt scalarOne (.inr 2) x = some A :=
    fun x => log_represents B.circuit scalarOne Set.univ (B.integer i) (B.integer 0)
      (fun _ => (i.val : ℂ) + 1) (fun y _ => ⟨B.integer_eval i y, integer_slit _⟩)
      (fun y _ => B.one_eval y) x (Set.mem_univ x)
  have hD : ∀ x, (quotientLogs B i j).evalAt scalarOne (.inr 2) x = some D :=
    fun x => log_represents ((numeratorLog B i).extend B.circuit) scalarOne Set.univ
      (.inl (B.integer j)) (.inl (B.integer 0)) (fun _ => (j.val : ℂ) + 1)
      (fun y _ => ⟨by simpa using B.integer_eval j y, integer_slit _⟩)
      (fun y _ => by simpa using B.one_eval y) x (Set.mem_univ x)
  have hdifference : (logDifference B i j).Represents scalarOne Set.univ (fun _ => A - D) :=
    shiftedSubtraction_represents _ scalarOne Set.univ _ _ _ _ _ (fun _ => A) (fun _ => D)
      (fun x _ => by simpa [quotientLogs] using hA x) (fun x _ => hD x)
      (fun x _ => by simpa [quotientLogs] using B.zero_eval x)
      (fun x _ => by simpa [quotientLogs] using B.logThree_eval x)
      (fun x _ => by simpa [quotientLogs] using B.one_eval x)
      (fun _ _ => ⟨lt_of_lt_of_le (by norm_num) (integer_log_re_nonneg _),
        by simp [A, integer_log_im, Real.pi_pos]⟩)
      (fun _ _ => by simp [D, integer_log_im, Real.pi_pos])
      (fun _ _ => by simp [A, D, sub_im, integer_log_im, Real.pi_pos])
  have hquotient : exp (A - D) = ((i.val : ℂ) + 1) / ((j.val : ℂ) + 1) := by
    rw [exp_sub, exp_log (slitPlane_ne_zero (integer_slit i.val)),
      exp_log (slitPlane_ne_zero (integer_slit j.val))]
  refine ⟨scalarOne_constantOne, fun x hx => ?_⟩
  rw [← hquotient]
  exact exponential_represents (logDifference B i j) scalarOne Set.univ _ _
    (fun _ => A - D) hdifference
    (fun y _ => by simpa [logDifference, shiftedSubtraction, subtractionCircuit, quotientLogs]
      using B.one_eval y) x hx

end Quotient

end IntegerBank

/-- Parameters are one less than the positive numerator and denominator. -/
def positiveRational (m n : Nat) :=
  (positiveIntegers (max m n)).quotient
    ⟨m, Nat.lt_succ_of_le (Nat.le_max_left _ _)⟩
    ⟨n, Nat.lt_succ_of_le (Nat.le_max_right _ _)⟩

theorem positiveRational_represents (m n : Nat) :
    (positiveRational m n).RepresentsConstantOne scalarOne Set.univ
      (fun _ => ((m : ℂ) + 1) / ((n : ℂ) + 1)) :=
  IntegerBank.quotient_represents _ _ _

theorem positiveRational_closed (m n : Nat) : (positiveRational m n).Closed :=
  IntegerBank.quotient_closed _ _ _

theorem positiveRational_stored (m n : Nat) :
    (positiveRational m n).dag.storedGateCount = 40 + 4 * (max m n - 2) :=
  IntegerBank.quotient_stored _ _ _

def positiveReciprocal (n : Nat) := positiveRational 0 n

theorem positiveReciprocal_represents (n : Nat) :
    (positiveReciprocal n).RepresentsConstantOne scalarOne Set.univ
      (fun _ => 1 / ((n : ℂ) + 1)) := by
  simpa [positiveReciprocal] using positiveRational_represents 0 n

theorem positiveReciprocal_closed (n : Nat) : (positiveReciprocal n).Closed :=
  positiveRational_closed 0 n

theorem positiveReciprocal_stored (n : Nat) :
    (positiveReciprocal n).dag.storedGateCount = 40 + 4 * (n - 2) := by
  simpa [positiveReciprocal] using positiveRational_stored 0 n

end Incidence.EMLCircuit
