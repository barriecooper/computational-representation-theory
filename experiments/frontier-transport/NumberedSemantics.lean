import NumberedCircuit

namespace NumberedSemantics

open Turing MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Tableau
open IndexedTableau NumberedLayout NumberedCircuit

variable {k : Nat} {State : Type} [Fintype State] [DecidableEq State]
variable (order : Numbering k State) (init : Nat → Nat → Loc k State → Bool)
variable (action : Situation k State → Action k Bool State)

def value (T : Nat) (x : List Bool) (w : Nat) : Bool :=
  (evalCode interpretation false x (orderedGates order init action x.length T)).getD w false

variable (x : List Bool) {T t c : Nat} {l : Loc k State}

theorem value_index {g : Nat} (hg : g < numGates k State T) :
    value order init action T x (x.length + g) = interpretation
      (gate order init action x.length T g).1
      (fun a => (gate order init action x.length T g).2[a.val]?.elim false
        (value order init action T x)) := by
  exact getD_evalCode interpretation false x (orderedGates_valid order init action x.length T)
    (by simp [orderedGates, hg])

/-- Every argument lookup in the gate equation succeeds and reads an earlier wire. -/
theorem value_operand {g : Nat} (hg : g < numGates k State T)
    (a : Fin (signature.Arity (gate order init action x.length T g).1)) :
    ∃ w, (gate order init action x.length T g).2[a.val]? = some w ∧ w < x.length + g := by
  have h := (orderedGates_valid order init action x.length T).getElem g
    (by simpa [orderedGates] using hg)
  simp only [orderedGates, List.getElem_map, List.getElem_range, Nat.add_zero] at h
  have ha : a.val < (gate order init action x.length T g).2.length := h.1.symm ▸ a.isLt
  exact ⟨_, List.getElem?_eq_getElem ha, h.2 _ (List.getElem_mem ha)⟩

theorem value_input {i : Nat} (hi : i < x.length) :
    value order init action T x i = x[i] := by
  rw [value, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp only [length_evalCode]; omega)]
  rw [Option.getD_some, (prefix_evalCode interpretation false x
    (orderedGates order init action x.length T)).getElem hi]

theorem value_false : value order init action T x x.length = false := by
  have h : 0 < numGates k State T := by simp [numGates]
  simpa [gate, interpretation] using value_index order init action x h

theorem value_true : value order init action T x (x.length + 1) = true := by
  have h : 1 < numGates k State T := by unfold numGates; omega
  simpa [gate, interpretation] using value_index order init action x h

abbrev wireValue (T : Nat) (t : Nat) (l : Loc k State) (c : Nat) : Bool :=
  value order init action T x (atWire order x.length T t l c)

theorem value_at (hl : l.ColOK T c) (ht : t ≤ T) :
    wireValue order init action x T t l c =
      if t = 0 then init T c l else
        let (op, a, b) := gateTerms order action l
        op.value (value order init action T x (resolve order x.length T t c a))
          (value order init action T x (resolve order x.length T t c b)) := by
  obtain ⟨hlo, hhi⟩ := wire_bounds order (n := x.length) ht hl
  have hg : atWire order x.length T t l c - x.length < numGates k State T := by omega
  have h := value_index order init action x hg
  rw [Nat.add_sub_of_le hlo, gate_at order hl init action] at h
  by_cases hz : t = 0
  · rw [ite_eq_left hz] at h ⊢
    exact h
  · rw [ite_eq_right hz] at h ⊢
    rcases he : gateTerms order action l with ⟨op, a, b⟩
    rw [he] at h
    cases op <;> exact h

/-- A situation gate conjoins named observations, independently of the code's wire order. -/
theorem situation_gate (ht : t + 1 ≤ T) (j : Fin (numSit k State)) (i : Fin (k + 1)) :
    let y := order.situations.symm j
    wireValue order init action x T (t + 1) (.glob (.sit j i)) 0 = true ↔
      wireValue order init action x T t (.gf (.state (some y.1)) true 7) 0 = true ∧
      wireValue order init action x T (t + 1) (.scan (.acc (.inRead y.2.1))) (2 * T) = true ∧
      ∀ i' : Fin k, i'.val < i.val →
        wireValue order init action x T (t + 1)
          (.scan (.acc (.read i' (y.2.2 i')))) (2 * T) = true := by
  dsimp only
  induction i using Fin.induction with
  | zero =>
    rw [value_at order init action x (l := .glob (.sit j 0)) rfl ht]
    simp [gateTerms, Op.value, resolve, scanAt, gfF, ColSel.apply, Guard.test]; rfl
  | succ i ih =>
    rw [value_at order init action x (l := .glob (.sit j i.succ)) rfl ht]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, gateTerms, Op.value, Fin.cases_succ,
      resolve, scanAt, Guard.test, Bool.false_eq_true, ColSel.apply, Bool.and_eq_true]
    change (wireValue order init action x T (t + 1) (.glob (.sit j i.castSucc)) 0 = true ∧
      _) ↔ _
    rw [ih]
    simp only [Fin.val_castSucc, Fin.val_succ, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun ⟨h₁, h₂⟩ i' hi' =>
      (Nat.lt_succ_iff_lt_or_eq.mp hi').elim (h₁ i') fun h => Fin.ext h ▸ h₂,
      fun h => ⟨fun i' hi' => h i' (by omega), h i (by omega)⟩⟩

/-- The actual attribute gate is an OR over the *ordered prefix* of the situation gates. -/
theorem attribute_prefix (ht : t + 1 ≤ T) (a : Attr k State)
    (j : Fin (numSit k State + 1)) :
    wireValue order init action x T (t + 1) (.glob (.attr a j)) 0 = true ↔
      ∃ i : Fin (numSit k State), i.val < j.val ∧
        wireValue order init action x T (t + 1) (.glob (.sit i (Fin.last k))) 0 = true ∧
        a.test (action (order.situations.symm i)) = true := by
  induction j using Fin.induction with
  | zero =>
    rw [value_at order init action x (l := .glob (.attr a 0)) rfl ht]
    simp [gateTerms, Op.value, resolve, value_false]
  | succ j ih =>
    rw [value_at order init action x (l := .glob (.attr a j.succ)) rfl ht]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, gateTerms, Op.value, Fin.cases_succ, Bool.or_eq_true]
    have hp : value order init action T x (resolve order x.length T (t + 1) 0
        (.node false (.glob (.attr a j.castSucc)) .same .always)) = true ↔
      ∃ i : Fin (numSit k State), i.val < j.val ∧
        wireValue order init action x T (t + 1) (.glob (.sit i (Fin.last k))) 0 = true ∧
        a.test (action (order.situations.symm i)) = true := ih
    rw [hp]
    split_ifs with ha
    · change (_ ∨ wireValue order init action x T (t + 1) (.glob (.sit j (Fin.last k))) 0 = true) ↔ _
      simp only [Fin.val_succ, Nat.lt_add_one_iff_lt_or_eq, or_and_right, exists_or,
        Fin.val_inj, exists_eq_left, ha, and_true]
    · simp only [resolve, value_false, Bool.false_eq_true, or_false, Fin.val_succ,
        Nat.lt_add_one_iff_lt_or_eq, or_and_right, exists_or, Fin.val_inj, exists_eq_left,
        ha, and_false]

theorem finished_attribute (ht : t + 1 ≤ T) (a : Attr k State) :
    wireValue order init action x T (t + 1) (.glob (.attr a (Fin.last _))) 0 =
      (List.ofFn order.situations.symm).any (fun y =>
        wireValue order init action x T (t + 1)
          (.glob (.sit (order.situations y) (Fin.last k))) 0 && a.test (action y)) := by
  rw [Bool.eq_iff_iff, attribute_prefix order init action x ht, List.any_eq_true]
  simp only [Fin.val_last, Fin.is_lt, true_and, List.mem_ofFn, Bool.and_eq_true]
  constructor
  · rintro ⟨i, hi, ha⟩
    exact ⟨order.situations.symm i, ⟨i, rfl⟩, by simpa using hi, ha⟩
  · rintro ⟨y, ⟨i, rfl⟩, hi, ha⟩
    exact ⟨i, by simpa using hi, ha⟩

theorem one_active_attribute (ht : t + 1 ≤ T)
    (chosen : Situation k State)
    (h : ∀ i : Fin (numSit k State),
      wireValue order init action x T (t + 1) (.glob (.sit i (Fin.last k))) 0 = true ↔
        i = order.situations chosen) (a : Attr k State) :
    wireValue order init action x T (t + 1) (.glob (.attr a (Fin.last _))) 0 =
      a.test (action chosen) := by
  rw [finished_attribute order init action x ht]
  apply completed_attribute_of_oneHot order a action _ chosen
  intro y
  exact (h (order.situations y)).trans order.situations.apply_eq_iff_eq

theorem no_active_attributes (ht : t + 1 ≤ T)
    (h : ∀ i : Fin (numSit k State),
      wireValue order init action x T (t + 1) (.glob (.sit i (Fin.last k))) 0 = false)
    (a : Attr k State) (j : Fin (numSit k State + 1)) :
    wireValue order init action x T (t + 1) (.glob (.attr a j)) 0 = false := by
  rw [Bool.eq_false_iff]
  intro ha
  obtain ⟨i, _, hs, _⟩ := (attribute_prefix order init action x ht a j).mp ha
  rw [h i] at hs
  cases hs

#print axioms value_index
#print axioms value_operand
#print axioms value_input
#print axioms value_at
#print axioms situation_gate
#print axioms attribute_prefix
#print axioms finished_attribute
#print axioms one_active_attribute
#print axioms no_active_attributes

end NumberedSemantics
