import NumberedSemantics

namespace NumberingTransport

open Turing MultiTapeTM Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Tableau
open IndexedTableau NumberedLayout NumberedCircuit NumberedSemantics

variable {k : Nat} {State : Type} [Fintype State] [DecidableEq State]
variable (left right : Numbering k State) (init : Nat → Nat → Loc k State → Bool)
variable (action : Situation k State → Action k Bool State) (x : List Bool) {T t c : Nat}

/-- Only completed, named features are compared. Situation and attribute prefixes can differ. -/
def FeatureAgreement (T t : Nat) : Prop :=
  (∀ f, wireValue left init action x T t (.gf f true 7) 0 =
    wireValue right init action x T t (.gf f true 7) 0) ∧
  ∀ c < numCols T, ∀ f, wireValue left init action x T t (.col f true 7) c =
    wireValue right init action x T t (.col f true 7) c

private abbrev refValue (order : Numbering k State) (t c : Nat) (r : Ref k State) : Bool :=
  value order init action T x (resolve order x.length T t c r)

private theorem named_ref_eq (r : Ref k State)
    (h : match r with
      | .node p l cs g => g.test x.length T c = true →
          wireValue left init action x T (if p then t - 1 else t) l (cs.apply T c) =
            wireValue right init action x T (if p then t - 1 else t) l (cs.apply T c)
      | _ => True) :
    refValue init action x (T := T) left t c r = refValue init action x (T := T) right t c r := by
  cases r with
  | fls => exact (value_false left init action x).trans (value_false right init action x).symm
  | tru => exact (value_true left init action x).trans (value_true right init action x).symm
  | inp =>
    unfold refValue resolve
    split_ifs with hi
    · have hlt : c - 1 < x.length := by omega
      rw [value_input left init action x hlt, value_input right init action x hlt]
    · rw [value_false, value_false]
  | node p l cs g =>
    by_cases hg : g.test x.length T c = true
    · simp only [refValue, resolve, hg, ↓reduceIte]
      exact h hg
    · simp only [refValue, resolve, hg, Bool.false_eq_true, ↓reduceIte, value_false]

private theorem same_gate {l : Loc k State} (ht : t + 1 ≤ T) (hc : l.ColOK T c)
    (op : Op) (a b : Ref k State)
    (hl : gateTerms left action l = (op, a, b))
    (hr : gateTerms right action l = (op, a, b))
    (ha : refValue init action x (T := T) left (t + 1) c a =
      refValue init action x (T := T) right (t + 1) c a)
    (hb : refValue init action x (T := T) left (t + 1) c b =
      refValue init action x (T := T) right (t + 1) c b) :
    wireValue left init action x T (t + 1) l c =
      wireValue right init action x T (t + 1) l c := by
  rw [value_at left init action x hc ht, value_at right init action x hc ht,
    ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.succ_ne_zero _), hl, hr]
  exact congrArg₂ op.value ha hb

theorem init_agreement : FeatureAgreement left right init action x T 0 := by
  constructor
  · intro f
    rw [value_at left init action x (l := .gf f true 7) rfl (Nat.zero_le _),
      value_at right init action x (l := .gf f true 7) rfl (Nat.zero_le _)]
    rfl
  · intro c hc f
    rw [value_at left init action x (l := .col f true 7) hc (Nat.zero_le _),
      value_at right init action x (l := .col f true 7) hc (Nat.zero_le _)]
    rfl

private theorem previous_col (ih : FeatureAgreement left right init action x T t)
    (f : ColFeat k) (cs : ColSel) (g : Guard) (hc : g.test x.length T c = true →
      cs.apply T c < numCols T) :
    refValue init action x (T := T) left (t + 1) c (colF f cs g) =
      refValue init action x (T := T) right (t + 1) c (colF f cs g) :=
  named_ref_eq left right init action x _ (fun h => ih.2 _ (hc h) f)

private theorem scan_nx (ht : t + 1 ≤ T) (hc : c < numCols T) :
    wireValue left init action x T (t + 1) (.scan .nx) c =
      wireValue right init action x T (t + 1) (.scan .nx) c :=
  same_gate left right init action x ht hc .not .inp .fls rfl rfl
    (named_ref_eq left right init action x _ trivial)
    (named_ref_eq left right init action x _ trivial)

private theorem scan_term (ih : FeatureAgreement left right init action x T t)
    (ht : t + 1 ≤ T) (hc : c < numCols T) (q : ScanQ k) :
    wireValue left init action x T (t + 1) (.scan (.term q)) c =
      wireValue right init action x T (t + 1) (.scan (.term q)) c := by
  apply same_gate left right init action x (l := .scan (.term q)) ht hc .and (scanTerm q : Ref k State × Ref k State).1
    (scanTerm q : Ref k State × Ref k State).2 rfl rfl
  · rcases q with (_ | (_ | _)) | ⟨i, s⟩ <;>
      exact previous_col left right init action x ih _ .same _ (fun _ => hc)
  · rcases q with (_ | (_ | _)) | ⟨i, s⟩
    · exact named_ref_eq left right init action x _ trivial
    · exact named_ref_eq left right init action x _ (fun _ => scan_nx left right init action x ht hc)
    · exact named_ref_eq left right init action x _ trivial
    · exact previous_col left right init action x ih _ .same _ (fun _ => hc)

private theorem scan_acc (ih : FeatureAgreement left right init action x T t)
    (ht : t + 1 ≤ T) (q : ScanQ k) (c : Nat) (hc : c < numCols T) :
    wireValue left init action x T (t + 1) (.scan (.acc q)) c =
      wireValue right init action x T (t + 1) (.scan (.acc q)) c := by
  induction c with
  | zero =>
    apply same_gate left right init action x (l := .scan (.acc q)) ht hc .or
      (scanAt (.acc q) .prev .pos) (scanAt (.term q) .same .always) rfl rfl
    · exact named_ref_eq left right init action x _ (by simp [scanAt, Guard.test])
    · exact named_ref_eq left right init action x _ (fun _ => scan_term left right init action x ih ht hc q)
  | succ c hcprev =>
    apply same_gate left right init action x (l := .scan (.acc q)) ht hc .or
      (scanAt (.acc q) .prev .pos) (scanAt (.term q) .same .always) rfl rfl
    · exact named_ref_eq left right init action x _ (fun _ => hcprev (by omega))
    · exact named_ref_eq left right init action x _ (fun _ => scan_term left right init action x ih ht hc q)

theorem scan_agreement (ih : FeatureAgreement left right init action x T t)
    (ht : t + 1 ≤ T) (hc : c < numCols T) (s : ScanLoc k) :
    wireValue left init action x T (t + 1) (.scan s) c =
      wireValue right init action x T (t + 1) (.scan s) c := by
  cases s with
  | nh i =>
    apply same_gate left right init action x (l := .scan (.nh i)) ht hc .not (colF (.head i) .same .always) .fls rfl rfl
    · exact previous_col left right init action x ih _ .same _ (fun _ => hc)
    · exact named_ref_eq left right init action x _ trivial
  | nx => exact scan_nx left right init action x ht hc
  | term q => exact scan_term left right init action x ih ht hc q
  | acc q => exact scan_acc left right init action x ih ht q c hc

theorem situation_agreement (ih : FeatureAgreement left right init action x T t)
    (ht : t + 1 ≤ T) (y : Situation k State) :
    wireValue left init action x T (t + 1) (.glob (.sit (left.situations y) (Fin.last k))) 0 =
      wireValue right init action x T (t + 1) (.glob (.sit (right.situations y) (Fin.last k))) 0 := by
  have hs (q : ScanQ k) := scan_agreement left right init action x ih ht
    (by simp [numCols] : 2 * T < numCols T) (.acc q)
  have h₁ := situation_gate left init action x ht (left.situations y) (Fin.last k)
  have h₂ := situation_gate right init action x ht (right.situations y) (Fin.last k)
  dsimp only at h₁ h₂
  rw [Bool.eq_iff_iff, h₁, h₂]
  simp only [Equiv.symm_apply_apply, ih.1, hs]

theorem attribute_agreement (ih : FeatureAgreement left right init action x T t)
    (ht : t + 1 ≤ T) (a : Attr k State) :
    wireValue left init action x T (t + 1) (.glob (.attr a (Fin.last _))) 0 =
      wireValue right init action x T (t + 1) (.glob (.attr a (Fin.last _))) 0 := by
  rw [finished_attribute left init action x ht, finished_attribute right init action x ht]
  simp only [situation_agreement left right init action x ih ht]
  exact completed_attribute_fold a action _ left right

private theorem feature_ref_agreement (ih : FeatureAgreement left right init action x T t)
    (ht : t + 1 ≤ T) (hc : c < numCols T) (r : Ref k State) (hr : FeatureRef r) :
    refValue init action x (T := T) left (t + 1) c r =
      refValue init action x (T := T) right (t + 1) c r := by
  apply named_ref_eq left right init action x r
  cases r with
  | fls | tru | inp => trivial
  | node p l cs gd =>
    cases p
    · rcases l with s | (⟨_, _⟩ | ⟨a, j⟩) | _ | _ <;> try contradiction
      · cases cs <;> try contradiction
        intro _
        exact scan_agreement left right init action x ih ht hc s
      · have hj : j = Fin.last _ := hr
        subst j
        intro _
        exact attribute_agreement left right init action x ih ht a
    · cases l with
      | scan | glob => contradiction
      | gf f b j =>
        rcases hr with ⟨⟨rfl, rfl⟩, _⟩
        intro _
        exact ih.1 f
      | col f b j =>
        rcases hr with ⟨⟨rfl, rfl⟩, hg⟩
        intro he
        exact ih.2 _ (guarded_column hc hg he) f

/-- Compare the running disjunction once the term gates agree. -/
private theorem chain_agreement (ht : t + 1 ≤ T)
    (mk : Bool → Fin 8 → Loc k State)
    (hc : ∀ j, (mk true j).ColOK T c)
    (hterms : ∀ (order : Numbering k State) j,
      gateTerms order action (mk true j) =
        (.or, Fin.cases (motive := fun _ => Ref k State) .fls
          (fun i => .node false (mk true i.castSucc) .same .always) j,
          .node false (mk false j) .same .always))
    (hterm : ∀ j, wireValue left init action x T (t + 1) (mk false j) c =
      wireValue right init action x T (t + 1) (mk false j) c) (j : Fin 8) :
    wireValue left init action x T (t + 1) (mk true j) c =
      wireValue right init action x T (t + 1) (mk true j) c := by
  induction j using Fin.induction with
  | zero =>
    exact same_gate left right init action x ht (hc 0) .or _ _
      (hterms left 0) (hterms right 0)
      (named_ref_eq left right init action x _ trivial)
      (named_ref_eq left right init action x _ (fun _ => hterm 0))
  | succ j ih =>
    exact same_gate left right init action x ht (hc j.succ) .or _ _
      (hterms left j.succ) (hterms right j.succ)
      (named_ref_eq left right init action x _ (fun _ => ih))
      (named_ref_eq left right init action x _ (fun _ => hterm j.succ))

theorem step_agreement (ih : FeatureAgreement left right init action x T t) (ht : t + 1 ≤ T) :
    FeatureAgreement left right init action x T (t + 1) := by
  constructor
  · intro f
    apply chain_agreement left right init action x ht (.gf f) (fun _ => rfl) (fun _ _ => rfl) _ 7
    intro j
    let p := (gfTerms (k := k) f).getD j (.fls, .fls)
    obtain ⟨ha, hb⟩ := gf_term_refs (List.getD_mem_or (gfTerms (k := k) f) j (.fls, .fls))
    exact same_gate left right init action x ht rfl .and p.1 p.2 rfl rfl
      (feature_ref_agreement left right init action x ih ht (by simp [numCols]) _ ha)
      (feature_ref_agreement left right init action x ih ht (by simp [numCols]) _ hb)
  · intro c hc f
    apply chain_agreement left right init action x ht (.col f) (fun _ => hc) (fun _ _ => rfl) _ 7
    intro j
    let p := (colTerms f : List (Ref k State × Ref k State)).getD j (.fls, .fls)
    obtain ⟨ha, hb⟩ := col_term_refs (List.getD_mem_or (colTerms (State := State) f) j (.fls, .fls))
    exact same_gate left right init action x ht hc .and p.1 p.2 rfl rfl
      (feature_ref_agreement left right init action x ih ht hc _ ha)
      (feature_ref_agreement left right init action x ih ht hc _ hb)

theorem agreement_through (ht : t ≤ T) :
    FeatureAgreement left right init action x T t := by
  induction t with
  | zero => exact init_agreement left right init action x
  | succ t ih =>
    exact step_agreement left right init action x (ih (Nat.le_of_succ_le ht)) ht

theorem output_agreement (T : Nat) :
    evalOutput x (orderedGates left init action x.length T) (outputIndex k State x.length T) =
      evalOutput x (orderedGates right init action x.length T) (outputIndex k State x.length T) :=
  (agreement_through left right init action x (Nat.le_refl T)).1 (.out (.one true))

private theorem frontier_value (tm : MultiTapeTM k Bool State) (l : Loc k State) :
    wireValue (frontierNumbering k State) (initBit tm) tm.actionOf x T t l c =
      val tm T x (wire x.length T t l c) := by
  unfold wireValue value
  rw [orderedGates_frontier]
  rfl

/-- Transport only the completed named features to Frontier's checked machine invariant. -/
theorem feature_spec (order : Numbering k State) (tm : MultiTapeTM k Bool State)
    (hn : x.length < 2 * T) (ht : t ≤ T) :
    let cfg := tm.runFrom (tm.initCfg x) t
    (∀ f, wireValue order (initBit tm) tm.actionOf x T t (.gf f true 7) 0 = gfSem cfg f) ∧
    ∀ c < numCols T, ∀ f,
      wireValue order (initBit tm) tm.actionOf x T t (.col f true 7) c = colSem T cfg c f := by
  obtain ⟨hg, hc⟩ := agreement_through order (frontierNumbering k State) (initBit tm) tm.actionOf x ht
  obtain ⟨hfg, hfc⟩ := invariant_le tm hn t ht
  exact ⟨fun f => (hg f).trans ((frontier_value x tm _).trans (hfg f)),
    fun c hc' f => (hc c hc' f).trans ((frontier_value x tm _).trans (hfc c hc' f))⟩

theorem halted_situations (order : Numbering k State) (tm : MultiTapeTM k Bool State)
    (hn : x.length < 2 * T) (ht : t + 1 ≤ T)
    (halt : (tm.runFrom (tm.initCfg x) t).state = none) (i : Fin (numSit k State)) :
    wireValue order (initBit tm) tm.actionOf x T (t + 1) (.glob (.sit i (Fin.last k))) 0 = false := by
  have hs := situation_gate order (initBit tm) tm.actionOf x ht i (Fin.last k)
  dsimp only at hs
  rw [Bool.eq_false_iff]
  intro he
  have h := (hs.mp he).1
  have hstate := (feature_spec x order tm hn (Nat.le_of_succ_le ht)).1
    (.state (some (order.situations.symm i).1))
  rw [hstate, gfSem, halt] at h
  simp at h

theorem halted_attributes (order : Numbering k State) (tm : MultiTapeTM k Bool State)
    (hn : x.length < 2 * T) (ht : t + 1 ≤ T)
    (halt : (tm.runFrom (tm.initCfg x) t).state = none)
    (a : Attr k State) (j : Fin (numSit k State + 1)) :
    wireValue order (initBit tm) tm.actionOf x T (t + 1) (.glob (.attr a j)) 0 = false :=
  no_active_attributes order (initBit tm) tm.actionOf x ht
    (halted_situations x order tm hn ht halt) a j

theorem halted_features_persist (order : Numbering k State) (tm : MultiTapeTM k Bool State)
    (hn : x.length < 2 * T) (ht : t + 1 ≤ T)
    (halt : (tm.runFrom (tm.initCfg x) t).state = none) :
    (∀ f, wireValue order (initBit tm) tm.actionOf x T (t + 1) (.gf f true 7) 0 =
      wireValue order (initBit tm) tm.actionOf x T t (.gf f true 7) 0) ∧
    ∀ c < numCols T, ∀ f,
      wireValue order (initBit tm) tm.actionOf x T (t + 1) (.col f true 7) c =
        wireValue order (initBit tm) tm.actionOf x T t (.col f true 7) c := by
  have hstep : tm.runFrom (tm.initCfg x) (t + 1) = tm.runFrom (tm.initCfg x) t := by
    rw [runFrom_succ, MultiTapeTM.step_of_halt halt]
  have now := feature_spec x order tm hn (Nat.le_of_succ_le ht)
  have next := feature_spec x order tm hn ht
  dsimp only at now next
  rw [hstep] at next
  exact ⟨fun f => (next.1 f).trans (now.1 f).symm,
    fun c hc f => (next.2 c hc f).trans (now.2 c hc f).symm⟩

#print axioms init_agreement
#print axioms scan_agreement
#print axioms situation_agreement
#print axioms attribute_agreement
#print axioms step_agreement
#print axioms agreement_through
#print axioms output_agreement
#print axioms feature_spec
#print axioms halted_situations
#print axioms halted_attributes
#print axioms halted_features_persist

end NumberingTransport
