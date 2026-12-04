import NumberedLayout

namespace NumberedCircuit

open Turing MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Tableau
open IndexedTableau NumberedLayout

variable {k : Nat} {State : Type} [Fintype State] (order : Numbering k State)
variable {n T t c : Nat} {l : Loc k State}

private theorem resolve_constants :
    resolve order n T t c .fls < atWire order n T t l c ∧
    resolve order n T t c .tru < atWire order n T t l c ∧
    resolve order n T t c .inp < atWire order n T t l c := by
  simp only [resolve, atWire]
  split <;> omega

private theorem resolve_prev (ht : 1 ≤ t) {l' : Loc k State} {cs : ColSel} {g : Guard}
    (h : g.test n T c = true → cs.apply T c < numCols T) :
    resolve order n T t c (.node true l' cs g) < atWire order n T t l c := by
  simp only [resolve, atWire, ↓reduceIte, Nat.sub_one_mul]
  split_ifs with hg
  · have := offset_lt order (h hg) l'
    have := Nat.le_mul_of_pos_left (blockSize k State T) ht
    omega
  · omega

private theorem resolve_cur {l' : Loc k State} {cs : ColSel} {g : Guard}
    (h : g.test n T c = true → offset order T (cs.apply T c) l' < offset order T c l) :
    resolve order n T t c (.node false l' cs g) < atWire order n T t l c := by
  simp only [resolve, atWire, Bool.false_eq_true, ↓reduceIte]
  split_ifs with hg
  · exact Nat.add_lt_add_left (h hg) _
  · omega

/-- Interface shared by the static guard and the named-feature semantic proof. -/
def FeatureRef : Ref k State → Prop
  | .fls | .tru | .inp => True
  | .node true (.gf _ b j) cs gd | .node true (.col _ b j) cs gd =>
    (b = true ∧ j = 7) ∧ (cs = .next → gd = .ltLast)
  | .node false (.glob (.attr _ j)) _ _ => j = Fin.last _
  | .node false (.scan _) .same _ => True
  | _ => False

theorem guarded_column {cs : ColSel} {gd : Guard} (hc : c < numCols T)
    (hnext : cs = .next → gd = .ltLast) (hg : gd.test n T c = true) :
    cs.apply T c < numCols T := by
  cases cs with
  | same => exact hc
  | prev => simp only [ColSel.apply]; omega
  | next => simpa only [ColSel.apply, hnext rfl, Guard.test, decide_eq_true_eq] using hg
  | last => simp [ColSel.apply, numCols]

theorem gf_term_refs {f : GFeat State} {p : Ref k State × Ref k State}
    (hp : p ∈ gfTerms f ∨ p = (.fls, .fls)) : FeatureRef p.1 ∧ FeatureRef p.2 := by
  rcases hp with hp | rfl
  · rcases f with (_ | q) | ((_ | _) | _) | _ <;>
      simp only [gfTerms, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [FeatureRef, halted, gfF, act]
  · exact ⟨trivial, trivial⟩

theorem col_term_refs {f : ColFeat k} {p : Ref k State × Ref k State}
    (hp : p ∈ colTerms f ∨ p = (.fls, .fls)) : FeatureRef p.1 ∧ FeatureRef p.2 := by
  rcases hp with hp | rfl
  · rcases f with _ | i | ⟨i, s⟩ <;>
      simp only [colTerms, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [FeatureRef, halted, gfF, colF, act, scanAt]
  · exact ⟨trivial, trivial⟩

private theorem feature_ref (ht : 1 ≤ t) (hc : c < numCols T)
    (hl : gfStart k State T ≤ offset order T c l) (r : Ref k State) (hr : FeatureRef r) :
    resolve order n T t c r < atWire order n T t l c := by
  rcases r with _ | _ | _ | ⟨_ | _, l', cs, gd⟩
  · exact (resolve_constants order).1
  · exact (resolve_constants order).2.1
  · exact (resolve_constants order).2.2
  · rcases l' with l' | (⟨_, _⟩ | ⟨v, j⟩) | _ | _ <;> try contradiction
    · cases cs <;> try contradiction
      exact resolve_cur order fun _ =>
        ((scan_offset_lt_globStart hc l').trans_le (Nat.le_add_right _ _)).trans_le hl
    · exact resolve_cur order fun _ =>
        (Nat.add_lt_add_left (globIndex_lt order (.attr v j)) _).trans_le hl
  · cases l' with
    | gf f b j => exact resolve_prev order ht (guarded_column hc hr.2)
    | col f b j => exact resolve_prev order ht (guarded_column hc hr.2)
    | scan | glob => contradiction

private theorem gf_refs (ht : 1 ≤ t) {f : GFeat State} {j : Fin 8}
    {p : Ref k State × Ref k State} (hp : p ∈ gfTerms f ∨ p = (.fls, .fls)) :
    resolve order n T t 0 p.1 < atWire order n T t (.gf f false j) 0 ∧
    resolve order n T t 0 p.2 < atWire order n T t (.gf f false j) 0 := by
  obtain ⟨ha, hb⟩ := gf_term_refs hp
  have hok (r : Ref k State) := feature_ref (n := n) (t := t) order ht
    (by simp [numCols] : 0 < numCols T) (l := .gf f false j) (Nat.le_add_right _ _) r
  exact ⟨hok _ ha, hok _ hb⟩

private theorem col_refs (ht : 1 ≤ t) (hc : c < numCols T) {f : ColFeat k} {j : Fin 8}
    {p : Ref k State × Ref k State} (hp : p ∈ colTerms f ∨ p = (.fls, .fls)) :
    resolve order n T t c p.1 < atWire order n T t (.col f false j) c ∧
    resolve order n T t c p.2 < atWire order n T t (.col f false j) c := by
  obtain ⟨ha, hb⟩ := col_term_refs hp
  have hok (r : Ref k State) := feature_ref (n := n) (t := t) order ht hc
    (l := .col f false j)
    (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)) r
  exact ⟨hok _ ha, hok _ hb⟩

private theorem chain_refs {j : Fin 8} {mk : Bool → Fin 8 → Loc k State}
    (hfalse : offset order T c (mk false j) < offset order T c (mk true j))
    (hprev : ∀ i : Fin 7, j = i.succ →
      offset order T c (mk true i.castSucc) < offset order T c (mk true i.succ)) :
    resolve order n T t c (Fin.cases (motive := fun _ => Ref k State) .fls
      (fun i => .node false (mk true i.castSucc) .same .always) j) <
      atWire order n T t (mk true j) c ∧
    resolve order n T t c (.node false (mk false j) .same .always) <
      atWire order n T t (mk true j) c := by
  refine ⟨?_, resolve_cur order fun _ => hfalse⟩
  cases j using Fin.cases with
  | zero => exact (resolve_constants order).1
  | succ i => exact resolve_cur order fun _ => hprev i rfl

variable [DecidableEq State]

theorem earlier_references (action : Situation k State → Action k Bool State)
    (ht : 1 ≤ t) (hl : l.ColOK T c) :
    resolve order n T t c (gateTerms order action l).2.1 < atWire order n T t l c ∧
    resolve order n T t c (gateTerms order action l).2.2 < atWire order n T t l c := by
  have hc := hl.lt
  have hprev (f : ColFeat k) :
      resolve order n T t c (colF f .same .always) < atWire order n T t l c :=
    resolve_prev order ht fun _ => hc
  rcases l with l | l | ⟨f, b, j⟩ | ⟨f, b, j⟩
  · rcases l with i | _ | q | q
    · exact ⟨hprev _, (resolve_constants order).1⟩
    · exact ⟨(resolve_constants order).2.2, (resolve_constants order).1⟩
    · rcases q with (_ | (_ | _)) | ⟨i, s⟩
      · exact ⟨resolve_prev order ht fun _ => hc, (resolve_constants order).2.1⟩
      · refine ⟨resolve_prev order ht fun _ => hc, resolve_cur order fun _ => ?_⟩
        simp only [offset, ColSel.apply, ScanLoc.idx, ScanQ.idx, symIdx]; omega
      · exact ⟨resolve_prev order ht fun _ => hc, (resolve_constants order).2.2⟩
      · exact ⟨hprev _, hprev _⟩
    · refine ⟨resolve_cur order fun hg => ?_, resolve_cur order fun _ => ?_⟩
      · simp only [Guard.test, decide_eq_true_eq] at hg
        simp only [offset, ColSel.apply, Nat.sub_one_mul]
        have := Nat.le_mul_of_pos_left (scanWidth k) hg
        have := scanWidth_pos (k := k)
        omega
      · simp only [offset, ColSel.apply, ScanLoc.idx]; omega
  · have hc0 : c = 0 := hl
    subst c
    have hlast (s : ScanLoc k) (g : GlobLoc k State) :
        resolve order n T t 0 (scanAt s .last .always) < atWire order n T t (.glob g) 0 :=
      resolve_cur order fun _ =>
        (scan_offset_lt_globStart (by simp [numCols] : 2 * T < numCols T) s).trans_le
          (Nat.le_add_right _ _)
    rcases l with ⟨j, i⟩ | ⟨v, j⟩
    · cases i using Fin.cases with
      | zero => exact ⟨resolve_prev order ht fun _ => by simp [ColSel.apply, numCols], hlast _ _⟩
      | succ i =>
        simp only [gateTerms, Fin.cases_succ]
        refine ⟨resolve_cur order fun _ => ?_, hlast _ _⟩
        simp only [offset, globIndex, Fin.val_castSucc, Fin.val_succ]; omega
    · cases j using Fin.cases with
      | zero => exact ⟨(resolve_constants order).1, (resolve_constants order).1⟩
      | succ j =>
        simp only [gateTerms, Fin.cases_succ]
        refine ⟨resolve_cur order fun _ => ?_, ?_⟩
        · simp only [offset, globIndex, Fin.val_castSucc, Fin.val_succ]; omega
        · split_ifs
          · refine resolve_cur order fun _ => ?_
            simp only [offset, globIndex, Fin.val_last]
            have := (Nat.succ_mul (j : Nat) (k + 1)).symm.trans_le
              (Nat.mul_le_mul_right _ j.isLt)
            omega
          · exact (resolve_constants order).1
  · have hc0 : c = 0 := hl
    subst c
    cases b
    · exact gf_refs order ht (List.getD_mem_or _ _ _)
    · exact chain_refs order (mk := .gf f)
        (by simp only [offset, gadgetIdx, Bool.toNat_false, Bool.toNat_true]; omega)
        (fun i _ => by
          simp only [offset, gadgetIdx, Bool.toNat_true, Fin.val_castSucc, Fin.val_succ]; omega)
  · cases b
    · exact col_refs order ht hc (List.getD_mem_or _ _ _)
    · exact chain_refs order (mk := .col f)
        (by simp only [offset, gadgetIdx, Bool.toNat_false, Bool.toNat_true]; omega)
        (fun i _ => by
          simp only [offset, gadgetIdx, Bool.toNat_true, Fin.val_castSucc, Fin.val_succ]; omega)

theorem orderedGates_valid (init : Nat → Nat → Loc k State → Bool)
    (action : Situation k State → Action k Bool State) (n T : Nat) :
    Program.IsCodeFrom signature n 0 (orderedGates order init action n T) := by
  refine Program.isCodeFrom_of_getElem fun g hg => ?_
  simp only [orderedGates, List.length_map, List.length_range, List.getElem_map,
    List.getElem_range, Nat.add_zero] at hg ⊢
  by_cases h₂ : g < 2
  · simp [gate, h₂]
  let B := blockSize k State T
  have hB : 0 < B := Nat.zero_lt_of_lt
    (offset_lt (T := T) order (by simp [numCols] : 0 < numCols T) (.scan .nx))
  let t := (g - 2) / B
  let r := (g - 2) % B
  have hr : r < B := Nat.mod_lt _ hB
  obtain ⟨c, l, hp⟩ : ∃ c l, position order T r = (c, l) := by
    exact ⟨_, _, rfl⟩
  have hp' := offset_position order hr
  rw [hp] at hp'
  obtain ⟨hc, he⟩ := hp'
  have hg' : atWire order n T t l c - n = g := by
    have hdm := Nat.div_add_mod' (g - 2) B
    change t * blockSize k State T + r = g - 2 at hdm
    simp only [atWire, he]
    omega
  have hn : n ≤ atWire order n T t l c := by simp only [atWire]; omega
  rw [← hg', gate_at order hc init action, Nat.add_sub_of_le hn]
  split_ifs with ht
  · simp
  · have refs := earlier_references order (n := n) (Nat.one_le_iff_ne_zero.mpr ht) hc (action := action)
    rcases h : gateTerms order action l with ⟨op, a, b⟩
    rw [h] at refs
    cases op <;> simp_all [argsOf]

theorem orderedGates_output_lt (init : Nat → Nat → Loc k State → Bool)
    (action : Situation k State → Action k Bool State) (n T : Nat) :
    outputIndex k State n T < n + (orderedGates order init action n T).length := by
  rw [outputIndex_frontier]
  simpa [orderedGates] using outWire_lt (k := k) (State := State) n T

theorem machineGates_valid (m : Incidence.BoundedTM0.Table q 2) (n f : Nat)
    (order : Numbering 1 (WritableTransport.Control q f)) :
    Program.IsCodeFrom signature n 0 (machineGates m n f order) :=
  orderedGates_valid order _ _ _ _

theorem machineBits_emits (m : Incidence.BoundedTM0.Table q 2) (n f : Nat)
    (order : Numbering 1 (WritableTransport.Control q f)) (x : Fin n → Bool) :
    ∃ bits, machineBits m n f order x = some bits := by
  have hout : outputIndex 1 (WritableTransport.Control q f) n (2 * n + f + 3) <
      n + (machineGates m n f order).length := orderedGates_output_lt order _ _ _ _
  unfold machineBits ExecutableCNF.bitsFromCode
  rw [ExecutableCNF.fromCode_valid _ _ _ (machineGates_valid m n f order) hout]
  exact ⟨_, rfl⟩

private theorem operand_sum_le (gs : List (Op × List Nat))
    (h : ∀ e ∈ gs, e.2.length ≤ 2) :
    (gs.map fun e => e.2.length).sum ≤ 2 * gs.length := by
  induction gs with
  | nil => simp
  | cons e gs ih =>
    have he := h e (by simp)
    have hs := ih (fun a ha => h a (List.mem_cons_of_mem e ha))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- The argument-list pass has at most two entries to inspect per emitted gate. -/
theorem numbered_operand_count (m : Incidence.BoundedTM0.Table q 2) (n f : Nat)
    (order : Numbering 1 (WritableTransport.Control q f)) :
    let gs := machineGates m n f order
    (gs.map fun e => e.2.length).sum ≤ 2 * gs.length := by
  apply operand_sum_le
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  rw [((machineGates_valid m n f order).getElem i hi).1]
  cases (machineGates m n f order)[i].1 with
  | const _ => exact Nat.zero_le _
  | not => decide
  | and | or => decide

#print axioms gf_term_refs
#print axioms col_term_refs
#print axioms earlier_references
#print axioms orderedGates_valid
#print axioms orderedGates_output_lt
#print axioms machineGates_valid
#print axioms machineBits_emits
#print axioms numbered_operand_count

end NumberedCircuit
