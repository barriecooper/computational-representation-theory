import ControlTable
import ExecutableCNF

namespace IndexedTableau

open Turing MultiTapeTM Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Tableau
open Incidence.BoundedTM0

/-- The three finite layout choices that do not reduce to arithmetic. -/
structure Numbering (k : Nat) (State : Type) [Fintype State] where
  situations : Situation k State ≃ Fin (numSit k State)
  attributes : Attr k State ≃ Fin (Fintype.card (Attr k State))
  states : Option State ≃ Fin (Fintype.card (Option State))

noncomputable def frontierNumbering (k : Nat) (State : Type) [Fintype State] :
    Numbering k State :=
  ⟨Fintype.equivFin _, Fintype.equivFin _, Fintype.equivFin _⟩

variable {k : Nat} {State : Type} [Fintype State]

def globAt (order : Numbering k State) (m : Nat) : GlobLoc k State :=
  if h : m < numSit k State * (k + 1) then
    .sit ⟨m / (k + 1), Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)⟩
      ⟨m % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
  else if h : (m - numSit k State * (k + 1)) / (numSit k State + 1) <
      Fintype.card (Attr k State) then
    .attr (order.attributes.symm ⟨_, h⟩)
      ⟨(m - numSit k State * (k + 1)) % (numSit k State + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  else .attr (.inMove 0) 0

def featureAt (order : Numbering k State) (m : Nat) : GFeat State :=
  if h : m < Fintype.card (Option State) then
    .state (order.states.symm ⟨m, h⟩)
  else .out (OutView.ofIndex (m - Fintype.card (Option State)))

def position (order : Numbering k State) (T r : Nat) : Nat × Loc k State :=
  if r < globStart k T then (r / scanWidth k, .scan (ScanLoc.ofIdx (r % scanWidth k)))
  else if r < gfStart k State T then (0, .glob (globAt order (r - globStart k T)))
  else if r < colStart k State T then
    let p := r - gfStart k State T
    (0, .gf (featureAt order (p / 16)) (gadgetB p) (gadgetJ p))
  else
    let p := r - colStart k State T
    let j := p % colWidth k
    (p / colWidth k, .col (ColFeat.ofIdx (j / 16)) (gadgetB j) (gadgetJ j))

theorem position_frontier (T r : Nat) :
    position (frontierNumbering k State) T r = posOf (State := State) (k := k) T r := rfl

def globIndex (order : Numbering k State) : GlobLoc k State → Nat
  | .sit j i => j * (k + 1) + i
  | .attr a j => numSit k State * (k + 1) + order.attributes a * (numSit k State + 1) + j

def featureIndex (order : Numbering k State) : GFeat State → Nat
  | .state q => order.states q
  | .out o => Fintype.card (Option State) + o.index

def offset (order : Numbering k State) (T c : Nat) : Loc k State → Nat
  | .scan l => c * scanWidth k + l.idx
  | .glob l => globStart k T + globIndex order l
  | .gf f b j => gfStart k State T + gadgetIdx (featureIndex order f) b j
  | .col f b j => colStart k State T + c * colWidth k + gadgetIdx f.idx b j

theorem offset_frontier (T c : Nat) (l : Loc k State) :
    offset (frontierNumbering k State) T c l = l.offset T c := rfl

def resolve (order : Numbering k State) (n T t c : Nat) : Ref k State → Nat
  | .fls => n
  | .tru => n + 1
  | .inp => if 1 ≤ c ∧ c ≤ n then c - 1 else n
  | .node p l cs g =>
    if g.test n T c then
      n + 2 + (if p then t - 1 else t) * blockSize k State T +
        offset order T (cs.apply T c) l
    else n

theorem resolve_frontier (n T t c : Nat) (r : Ref k State) :
    resolve (frontierNumbering k State) n T t c r = r.resolve n T t c := rfl

variable [DecidableEq State]

/-- Reuse the feature terms and guards. The global chains consult the supplied numbering. -/
def gateTerms (order : Numbering k State) (actOf : Situation k State → Action k Bool State) :
    Loc k State → Op × Ref k State × Ref k State
  | .scan (.nh i) => (.not, colF (.head i) .same .always, .fls)
  | .scan .nx => (.not, .inp, .fls)
  | .scan (.term q) => (.and, scanTerm q)
  | .scan (.acc q) => (.or, scanAt (.acc q) .prev .pos, scanAt (.term q) .same .always)
  | .glob (.sit j i) =>
    let y := order.situations.symm j
    (.and, Fin.cases (motive := fun _ => Ref k State) (gfF (.state (some y.1)))
        (fun i' => .node false (.glob (.sit j i'.castSucc)) .same .always) i,
      Fin.cases (motive := fun _ => Ref k State) (scanAt (.acc (.inRead y.2.1)) .last .always)
        (fun i' => scanAt (.acc (.read i' (y.2.2 i'))) .last .always) i)
  | .glob (.attr a j) =>
    (.or, Fin.cases (motive := fun _ => Ref k State) .fls
        (fun j' => .node false (.glob (.attr a j'.castSucc)) .same .always) j,
      Fin.cases (motive := fun _ => Ref k State) .fls
        (fun j' => if a.test (actOf (order.situations.symm j')) then
          .node false (.glob (.sit j' (Fin.last k))) .same .always else .fls) j)
  | .gf f false j => (.and, (gfTerms f).getD j (.fls, .fls))
  | .gf f true j =>
    (.or, Fin.cases (motive := fun _ => Ref k State) .fls
        (fun j' => .node false (.gf f true j'.castSucc) .same .always) j,
      .node false (.gf f false j) .same .always)
  | .col f false j => (.and, (colTerms f).getD j (.fls, .fls))
  | .col f true j =>
    (.or, Fin.cases (motive := fun _ => Ref k State) .fls
        (fun j' => .node false (.col f true j'.castSucc) .same .always) j,
      .node false (.col f false j) .same .always)

/-- A gate consults at most one transition record, determined solely by its position. -/
theorem gateTerms_singleLookup (order : Numbering k State) (l : Loc k State) :
    ∃ probe : Option (Situation k State), ∀ a b : Situation k State → Action k Bool State,
      (∀ y ∈ probe, a y = b y) → gateTerms order a l = gateTerms order b l := by
  cases l with
  | scan s => cases s <;> exact ⟨none, fun _ _ _ => rfl⟩
  | gf _ b _ | col _ b _ => cases b <;> exact ⟨none, fun _ _ _ => rfl⟩
  | glob g =>
    cases g with
    | sit => exact ⟨none, fun _ _ _ => rfl⟩
    | attr attr j =>
      refine Fin.cases ?_ (fun i => ?_) j
      · exact ⟨none, fun _ _ _ => rfl⟩
      · refine ⟨some (order.situations.symm i), fun a b h => ?_⟩
        have he := h (order.situations.symm i) (by simp)
        simp only [gateTerms, Fin.cases_succ, he]

theorem gateTerms_frontier (tm : MultiTapeTM k Bool State) (l : Loc k State) :
    gateTerms (frontierNumbering k State) tm.actionOf l = table tm l := rfl

def gate (order : Numbering k State) (initialBit : Nat → Nat → Loc k State → Bool)
    (actOf : Situation k State → Action k Bool State) (n T g : Nat) : Op × List Nat :=
  if g < 2 then (.const (decide (g = 1)), [])
  else
    let B := blockSize k State T
    let t := (g - 2) / B
    let (c, l) := position order T ((g - 2) % B)
    if t = 0 then (.const (initialBit T c l), [])
    else
      let (op, a, b) := gateTerms order actOf l
      (op, argsOf op (resolve order n T t c a) (resolve order n T t c b))

theorem gate_frontier (tm : MultiTapeTM k Bool State) (n T g : Nat) :
    gate (frontierNumbering k State) (initBit tm) tm.actionOf n T g = gateCode tm n T g := by
  unfold gate gateCode
  split
  · rfl
  · dsimp only
    rw [position_frontier]
    generalize posOf (k := k) (State := State) T ((g - 2) % blockSize k State T) = p
    rcases p with ⟨c, l⟩
    simp only [gateAt, gateTerms_frontier, resolve_frontier]

def orderedGates (order : Numbering k State) (initialBit : Nat → Nat → Loc k State → Bool)
    (actOf : Situation k State → Action k Bool State) (n T : Nat) : List (Op × List Nat) :=
  (List.range (numGates k State T)).map (gate order initialBit actOf n T)

theorem orderedGates_frontier (tm : MultiTapeTM k Bool State) (n T : Nat) :
    orderedGates (frontierNumbering k State) (initBit tm) tm.actionOf n T = gates tm n T := by
  unfold orderedGates gates
  exact List.map_congr_left (fun g _ => gate_frontier tm n T g)

/-- The output wire lands in the named output feature after the option-state slots. -/
def outputIndex (k : Nat) (State : Type) [Fintype State] (n T : Nat) : Nat :=
  n + 2 + T * blockSize k State T +
    (gfStart k State T + gadgetIdx (Fintype.card (Option State) + (OutView.one true).index) true 7)

omit [DecidableEq State] in
theorem outputIndex_frontier (n T : Nat) :
    outputIndex k State n T = outWire k State n T := rfl

def recordAction (m : Table q 2) (f : Nat) (y : Situation 1 (WritableTransport.Control q f)) :
    Action 1 Bool (WritableTransport.Control q f) :=
  ControlTable.decodeAction ((ControlTable.transitionTable m f)[(ControlTable.rowIndex q f
    ((ControlTable.controlIndex q f y.1, WritableTransport.decode y.2.1),
      WritableTransport.decode (y.2.2 0))).val])

theorem recordAction_frontier (m : Table q 2) (f : Nat)
    (y : Situation 1 (WritableTransport.Control q f)) :
    recordAction m f y = (WritableTransport.machine m f).actionOf y := by
  rcases y with ⟨s, input, work⟩
  rw [recordAction, ControlTable.transitionTable_lookup]
  exact (MultiTapeTM.tr_ofTr _ _ _ _ _).symm

theorem record_test (m : Table q 2) (f : Nat) (y : Situation 1 (WritableTransport.Control q f))
    (a : Attr 1 (WritableTransport.Control q f)) :
    a.test (recordAction m f y) = a.test ((WritableTransport.machine m f).actionOf y) := by
  rw [recordAction_frontier]

/-- Executable gate generation given explicit finite numbering tables. -/
def machineGates (m : Table q 2) (n f : Nat) (order : Numbering 1 (WritableTransport.Control q f)) :
    List (Op × List Nat) :=
  let actions := ControlTable.transitionTable m f
  orderedGates order (initBit (WritableTransport.machine m f))
    (fun y => ControlTable.decodeAction (actions[(ControlTable.rowIndex q f
      ((ControlTable.controlIndex q f y.1, WritableTransport.decode y.2.1),
        WritableTransport.decode (y.2.2 0))).val])) n (2 * n + f + 3)

theorem machineGates_frontier (m : Table q 2) (n f : Nat) :
    machineGates m n f (frontierNumbering 1 (WritableTransport.Control q f)) =
      gates (WritableTransport.machine m f) n (2 * n + f + 3) := by
  unfold machineGates
  have h : recordAction m f = (WritableTransport.machine m f).actionOf := funext
    (recordAction_frontier m f)
  change orderedGates _ _ (recordAction m f) _ _ = _
  rw [h, orderedGates_frontier]

theorem machineGates_length (m : Table q 2) (n f : Nat)
    (order : Numbering 1 (WritableTransport.Control q f)) :
    (machineGates m n f order).length + n = TableauCNF.wirePolynomial q n f := by
  rw [← TableauCNF.wireCount_eq m]
  simp [machineGates, orderedGates, TableauCNF.wireCount, gates, Nat.add_comm]

/-- The two list/vector enumerations charge one query per record and per gate. -/
theorem enumeration_calls (m : Table q 2) (n f : Nat)
    (order : Numbering 1 (WritableTransport.Control q f)) :
    (ControlTable.transitionTable m f).toList.length + (machineGates m n f order).length =
      9 * ControlTable.controlCount q f + (TableauCNF.wirePolynomial q n f - n) := by
  rw [ControlTable.transitionTable_length]
  have h := machineGates_length m n f order
  omega

def machineBits (m : Table q 2) (n f : Nat) (order : Numbering 1 (WritableTransport.Control q f))
    (x : Fin n → Bool) : Option (List Bool) :=
  ExecutableCNF.bitsFromCode (machineGates m n f order)
    (outputIndex 1 (WritableTransport.Control q f) n (2 * n + f + 3)) x

theorem machineBits_frontier (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    machineBits m n f (frontierNumbering 1 (WritableTransport.Control q f)) x =
      some (ExecutableCNF.writeBits (FixedTableauCNF.fixedFormula m n f x)) := by
  rw [machineBits, machineGates_frontier, outputIndex_frontier, ExecutableCNF.bitsFromCode_tableau]

private def sumIndex (e : α ≃ Fin a) (d : β ≃ Fin b) : α ⊕ β ≃ Fin (a + b) :=
  (Equiv.sumCongr e d).trans finSumFinEquiv

private def productIndex (e : α ≃ Fin a) (d : β ≃ Fin b) : α × β ≃ Fin (a * b) :=
  (Equiv.prodCongr e d).trans finProdFinEquiv

private def optionIndex (e : α ≃ Fin a) : Option α ≃ Fin (a + 1) :=
  (Equiv.optionCongr e).trans (finSuccEquiv a).symm

private def reindexCard [Fintype α] (e : α ≃ Fin n) : α ≃ Fin (Fintype.card α) :=
  e.trans (finCongr (by rw [Fintype.card_congr e, Fintype.card_fin]))

def symbolIndex : Option Bool ≃ Code 2 :=
  ⟨WritableTransport.decode, WritableTransport.symbol, WritableTransport.symbol_decode,
    WritableTransport.decode_symbol⟩

def movementIndex : SignType ≃ Fin 3 where
  toFun
    | .neg => 0
    | .zero => 1
    | .pos => 2
  invFun i := if i = 0 then .neg else if i = 1 then .zero else .pos
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

def situationIndex (q f : Nat) :
    Situation 1 (WritableTransport.Control q f) ≃ Fin (ControlTable.controlCount q f * 3 * 3) :=
  ((Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr (Equiv.prodCongr (ControlTable.controlIndex q f) symbolIndex)
      ((Equiv.funUnique (Fin 1) (Option Bool)).trans symbolIndex))).trans (ControlTable.rowIndex q f)

theorem situationIndex_row (q f : Nat) (y : Situation 1 (WritableTransport.Control q f)) :
    situationIndex q f y = ControlTable.rowIndex q f
      ((ControlTable.controlIndex q f y.1, WritableTransport.decode y.2.1),
        WritableTransport.decode (y.2.2 0)) := rfl

def attributeIndex (q f : Nat) :
    Attr 1 (WritableTransport.Control q f) ≃ Fin (ControlTable.controlCount q f + 14) :=
  let moves := productIndex (Equiv.refl (Fin 1)) movementIndex
  let writes := productIndex (Equiv.refl (Fin 1)) (optionIndex symbolIndex)
  let e := (Attr.proxyTypeEquiv 1 (WritableTransport.Control q f)).symm.trans
    (sumIndex (optionIndex (ControlTable.controlIndex q f))
      (sumIndex movementIndex
        (sumIndex ((Equiv.sigmaEquivProd (Fin 1) _).trans writes)
          (sumIndex ((Equiv.sigmaEquivProd (Fin 1) _).trans moves) symbolIndex))))
  e.trans (finCongr (by omega))

/-- A fully executable order. It carries no claim about Frontier's choice of permutation. -/
def concreteNumbering (q f : Nat) : Numbering 1 (WritableTransport.Control q f) :=
  ⟨reindexCard (situationIndex q f), reindexCard (attributeIndex q f),
    reindexCard (optionIndex (ControlTable.controlIndex q f))⟩

/-- A completed attribute fold is invariant under any permutation of the situations.
This theorem concerns the completed Boolean fold, not the gates of its intermediate prefixes. -/
theorem completed_attribute_fold (a : Attr k State)
    (action : Situation k State → Action k Bool State) (enabled : Situation k State → Bool)
    (left right : Numbering k State) :
    (List.ofFn left.situations.symm).any (fun y => enabled y && a.test (action y)) =
      (List.ofFn right.situations.symm).any (fun y => enabled y && a.test (action y)) := by
  apply List.Perm.any_eq
  apply List.perm_of_nodup_nodup_toFinset_eq
    (List.nodup_ofFn_ofInjective left.situations.symm.injective)
    (List.nodup_ofFn_ofInjective right.situations.symm.injective)
  ext y
  simp only [List.mem_toFinset, List.mem_ofFn]
  exact ⟨fun _ => ⟨right.situations y, right.situations.symm_apply_apply y⟩,
    fun _ => ⟨left.situations y, left.situations.symm_apply_apply y⟩⟩

theorem completed_attribute_of_oneHot (order : Numbering k State) (a : Attr k State)
    (action : Situation k State → Action k Bool State) (enabled : Situation k State → Bool)
    (chosen : Situation k State) (h : ∀ y, enabled y = true ↔ y = chosen) :
    (List.ofFn order.situations.symm).any (fun y => enabled y && a.test (action y)) =
      a.test (action chosen) := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨y, _, hy⟩
    simp only [Bool.and_eq_true] at hy
    obtain ⟨hen, htest⟩ := hy
    rwa [(h y).mp hen] at htest
  · intro htest
    refine ⟨chosen, List.mem_ofFn.mpr ⟨order.situations chosen, order.situations.symm_apply_apply chosen⟩, ?_⟩
    simp only [Bool.and_eq_true]
    exact ⟨(h chosen).mpr rfl, htest⟩

theorem concrete_prefix :
    let m : Table 0 2 := #v[.accept]
    let query := gate (concreteNumbering 0 0) (initBit (WritableTransport.machine m 0))
      (recordAction m 0) 0 3
    [query 0, query 1, query 2, query 3] =
      [(.const false, []), (.const true, []), (.const false, []), (.const false, [])] := by
  decide

theorem concrete_actions :
    let step := recordAction WritableTransport.revisit 7
      ((.inl (0, 7)), some true, fun _ => some true)
    let write := recordAction WritableTransport.revisit 7
      ((.inl (1, 6)), none, fun _ => none)
    let terminal := recordAction (#v[.accept] : Table 0 2) 0
      ((.inl (0, 0)), none, fun _ => none)
    step.workTapes 0 = (none, .neg) ∧
      write.workTapes 0 = (some (some true), 0) ∧ terminal.output = some true := by
  dsimp only
  simp only [recordAction_frontier, MultiTapeTM.actionOf, WritableTransport.machine,
    MultiTapeTM.tr_ofTr]
  exact ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 6000 in
theorem gate_at_block_boundary :
    let State := WritableTransport.Control 0 0
    let m : Table 0 2 := #v[.accept]
    let B := blockSize 1 State 3
    let ord := concreteNumbering 0 0
    let query := gate ord (initBit (WritableTransport.machine m 0)) (recordAction m 0) 0 3
    query (B + 1) = (.const false, []) ∧
      query (B + 2) = (.not, [2 + colStart 1 State 3 + 31]) := by
  decide

set_option maxRecDepth 6000 in
/-- Even an initial constant can change at a fixed wire when the state order is changed. -/
theorem state_order_changes_code :
    let State := WritableTransport.Control 0 0
    let m : Table 0 2 := #v[.accept]
    let order := concreteNumbering 0 0
    let start : Option State := some (.inr true)
    let swapped := { order with states := (Equiv.swap start none).trans order.states }
    let g := 2 + gfStart 1 State 3 + gadgetIdx (order.states start).val true 7
    let query := fun ord => gate ord (initBit (WritableTransport.machine m 0)) (recordAction m 0) 0 3 g
    query order = (.const true, []) ∧ query swapped = (.const false, []) := by
  decide

theorem machineBits_accepts_at_frontier_order (m : Table q 2) (n f : Nat)
    (x : Fin n → Bool) :
    (∃ bits, machineBits m n f (frontierNumbering 1 (WritableTransport.Control q f)) x = some bits ∧
      ExecutableCNF.EncodedSat (TableauCNF.wireCount m n f) bits) ↔ TableauCNF.Accepts m n f x := by
  rw [machineBits_frontier]
  constructor
  · rintro ⟨bits, hbits, hsat⟩
    cases Option.some.inj hbits
    exact (ExecutableCNF.fixedBits_accepts m n f x).mp hsat
  · intro h
    exact ⟨_, rfl, (ExecutableCNF.fixedBits_accepts m n f x).mpr h⟩

#print axioms Fintype.equivFin
#print axioms position_frontier
#print axioms offset_frontier
#print axioms resolve_frontier
#print axioms gateTerms_singleLookup
#print axioms gateTerms_frontier
#print axioms gate_frontier
#print axioms orderedGates_frontier
#print axioms outputIndex_frontier
#print axioms recordAction_frontier
#print axioms record_test
#print axioms machineGates
#print axioms machineGates_frontier
#print axioms machineGates_length
#print axioms enumeration_calls
#print axioms machineBits
#print axioms machineBits_frontier
#print axioms situationIndex_row
#print axioms attributeIndex
#print axioms concreteNumbering
#print axioms completed_attribute_fold
#print axioms completed_attribute_of_oneHot
#print axioms concrete_prefix
#print axioms concrete_actions
#print axioms gate_at_block_boundary
#print axioms state_order_changes_code
#print axioms machineBits_accepts_at_frontier_order

end IndexedTableau
