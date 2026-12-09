module

public import CRT.SAT.Affine.Rows.Core

@[expose] public section

namespace Incidence.AffineRows

/-- Successful outputs have at most one augmented row per boundary column. -/
def echelon : {k : Nat} → Rows k → Option (Rows k)
  | 0, rs => if rs.all (fun r => !r.rhs) then some [] else none
  | _ + 1, rs =>
    let (qs, p) := step rs
    (echelon qs).map fun ts => p.toList ++ ts.map Row.lift

def Accepts (s : Option (Rows k)) (x : Bits k) : Prop :=
  match s with
  | none => False
  | some rs => Holds rs x

def member (s : Option (Rows k)) (x : Bits k) : Bool :=
  match s with
  | none => false
  | some rs => test rs x

theorem member_correct (s : Option (Rows k)) (x : Bits k) :
    member s x = true ↔ Accepts s x := by
  cases s <;> simp [member, Accepts, test_correct]

theorem echelon_correct (rs : Rows k) (x : Bits k) :
    Accepts (echelon rs) x ↔ Holds rs x := by
  induction k with
  | zero =>
    simp only [echelon]
    split
    · rename_i h
      have hz := List.all_eq_true.mp h
      exact ⟨fun _ r hr => by exact ((by simpa using hz r hr : r.rhs = false)).symm, fun _ _ hm => by cases hm⟩
    · rename_i h
      exact ⟨False.elim, fun hx => h (List.all_eq_true.mpr fun r hr =>
        by have he : false = r.rhs := hx r hr; simpa using he.symm)⟩
  | succ k ih =>
    let q := step rs
    have hi := ih q.1 (restrict x)
    have he := step_correct rs x
    cases h : echelon q.1 with
    | none =>
      change Accepts ((echelon q.1).map _) x ↔ Holds rs x
      rw [h] at hi ⊢
      exact ⟨False.elim, fun hx => hi.mpr (he.mpr hx).1⟩
    | some ts =>
      change Accepts ((echelon q.1).map _) x ↔ Holds rs x
      rw [h] at hi ⊢
      change Holds (q.2.toList ++ ts.map Row.lift) x ↔ Holds rs x
      rw [← he]
      simp only [Holds, List.forall_mem_append, List.forall_mem_map, Row.holds_lift,
        Option.mem_toList]
      exact and_comm.trans (and_congr_left fun _ => hi)

theorem echelon_length (rs : Rows k) (ts : Rows k) (h : echelon rs = some ts) :
    ts.length ≤ k := by
  induction k with
  | zero =>
    simp only [echelon] at h
    split at h <;> cases h
    simp
  | succ k ih =>
    let q := step rs
    change (echelon q.1).map _ = some ts at h
    cases he : echelon q.1 with
    | none => simp [he] at h
    | some us =>
      simp only [he, Option.map_some, Option.some.injEq] at h
      subst ts
      simp only [List.length_append, List.length_map]
      have hp : q.2.toList.length ≤ 1 := by cases q.2 <;> simp
      exact Nat.add_le_add hp (ih _ _ he) |>.trans_eq (Nat.add_comm 1 k)

/-- The retained coefficient rows can realize arbitrary prescribed left-hand
side values. This is the independence of the rows over the two-element field. -/
theorem echelon_independent (rs : Rows k) (ts : Rows k) (he : echelon rs = some ts)
    (bs : List Bool) (hb : bs.length = ts.length) :
    ∃ x : Bits k, ts.map (·.eval x) = bs := by
  induction k generalizing bs with
  | zero =>
    simp only [echelon] at he
    split at he <;> cases he
    have hn : bs = [] := List.eq_nil_of_length_eq_zero hb
    exact ⟨Fin.elim0, hn.symm⟩
  | succ k ih =>
    let q := step rs
    change (echelon q.1).map _ = some ts at he
    cases hr : echelon q.1 with
    | none => simp [hr] at he
    | some us =>
      simp only [hr, Option.map_some, Option.some.injEq] at he
      subst ts
      change bs.length = (q.2.toList ++ us.map Row.lift).length at hb
      change ∃ x : Bits (k + 1), (q.2.toList ++ us.map Row.lift).map (·.eval x) = bs
      have hl (x : Bits (k + 1)) :
          (us.map Row.lift).map (·.eval x) = us.map (·.eval (restrict x)) := by
        simp only [List.map_map, Function.comp_def, Row.eval_lift]
      cases hp : q.2 with
      | none =>
        simp only [hp, Option.toList_none, List.nil_append, List.length_map] at hb ⊢
        obtain ⟨x, hx⟩ := ih _ _ hr _ hb
        exact ⟨extend x false, by rw [hl, restrict_extend, hx]⟩
      | some p =>
        have hpivot : pivot rs = some p := hp
        have ht := (pivot_some hpivot).2
        simp only [hp, Option.toList_some, List.cons_append, List.nil_append,
          List.length_cons, List.length_map] at hb ⊢
        cases bs with
        | nil => simp at hb
        | cons b bs =>
          simp only [List.length_cons, Nat.succ.injEq] at hb
          obtain ⟨x, hx⟩ := ih _ _ hr _ hb
          refine ⟨extend x (p.trim.eval x ^^ b), ?_⟩
          simp only [List.map_cons, hl, restrict_extend, hx, List.cons.injEq, and_true]
          rw [Row.eval_succ, restrict_extend, ht, Bool.true_and, extend_last]
          cases p.trim.eval x <;> cases b <;> decide

theorem echelon_failure (rs : Rows k) : echelon rs = none ↔ ¬∃ x, Holds rs x := by
  constructor
  · rintro he ⟨x, hx⟩
    have ht := (echelon_correct rs x).mpr hx
    rwa [he] at ht
  · induction k with
    | zero =>
      intro h
      simp only [echelon]
      split
      · rename_i hz
        exact False.elim (h ⟨Fin.elim0, fun r hr =>
          by exact ((by simpa using List.all_eq_true.mp hz r hr : r.rhs = false)).symm⟩)
      · rfl
    | succ k ih =>
      intro h
      let q := step rs
      have hq : ¬∃ x, Holds q.1 x := fun ⟨x, hx⟩ => h ⟨back q.2 x, back_correct rs x hx⟩
      change (echelon q.1).map _ = none
      rw [ih _ hq]
      rfl

/-- A trace keeps only the optional pivot for each removed hidden column. -/
inductive Trace (k : Nat) : Nat → Type where
  | done : Trace k 0
  | push : Trace k h → Option (Row (k + h + 1)) → Trace k (h + 1)

/-- Materialize each reconstructed prefix so subsequent pivots read it by index. -/
def Trace.liftVector : Trace k h → Bits k → Vector Bool (k + h)
  | .done, x => Vector.ofFn x
  | .push t p, x =>
    let z := t.liftVector x
    Vector.ofFn (back p z.get)

def Trace.lift (t : Trace k h) (x : Bits k) : Bits (k + h) :=
  (t.liftVector x).get

@[simp] theorem Trace.lift_done (x : Bits k) : (Trace.done : Trace k 0).lift x = x := by
  funext i
  exact get_ofFn _ i

theorem Trace.lift_push (t : Trace k h) (p : Option (Row (k + h + 1))) (x : Bits k) :
    (t.push p).lift x = back p (t.lift x) := by
  funext i
  exact get_ofFn _ i

def retain : (h : Nat) → Bits (k + h) → Bits k
  | 0, x => x
  | h + 1, x => retain h (restrict x)

@[simp] theorem Trace.retain_lift (t : Trace k h) (x : Bits k) :
    retain h (t.lift x) = x := by
  induction t with
  | done => exact lift_done x
  | push _ _ ih => simpa only [lift_push, retain, restrict_back] using ih

def eliminate : (h : Nat) → Rows (k + h) → Rows k × Trace k h
  | 0, rs => (rs, .done)
  | h + 1, rs =>
    let (qs, p) := step rs
    let (ts, t) := eliminate h qs
    (ts, t.push p)

def summarize (h : Nat) (rs : Rows (k + h)) : Option (Rows k) × Trace k h :=
  let (ts, t) := eliminate h rs
  (echelon ts, t)

theorem eliminate_lift (h : Nat) (rs : Rows (k + h)) (x : Bits k)
    (hx : Holds (eliminate h rs).1 x) : Holds rs ((eliminate h rs).2.lift x) := by
  induction h with
  | zero => simpa only [eliminate, Trace.lift_done] using hx
  | succ h ih =>
    change Holds rs (((eliminate h (step rs).1).2.push (step rs).2).lift x)
    rw [Trace.lift_push]
    exact back_correct rs _ (ih (step rs).1 hx)

theorem eliminate_restrict (h : Nat) (rs : Rows (k + h)) (z : Bits (k + h))
    (hz : Holds rs z) : Holds (eliminate h rs).1 (retain h z) := by
  induction h with
  | zero => exact hz
  | succ h ih => exact ih _ _ ((step_correct rs z).mpr hz).1

theorem summarize_correct (h : Nat) (rs : Rows (k + h)) (x : Bits k) :
    Accepts (summarize h rs).1 x ↔ ∃ z, Holds rs z ∧ retain h z = x := by
  change Accepts (echelon (eliminate h rs).1) x ↔ _
  rw [echelon_correct]
  exact ⟨fun hx => ⟨(eliminate h rs).2.lift x, eliminate_lift h rs x hx, Trace.retain_lift _ _⟩,
    fun ⟨z, hz, he⟩ => he ▸ eliminate_restrict h rs z hz⟩

theorem summarize_lift (h : Nat) (rs : Rows (k + h)) (x : Bits k)
    (hx : Accepts (summarize h rs).1 x) :
    Holds rs ((summarize h rs).2.lift x) ∧ retain h ((summarize h rs).2.lift x) = x :=
  ⟨eliminate_lift h rs x ((echelon_correct _ _).mp hx), Trace.retain_lift _ _⟩

theorem summarize_failure (h : Nat) (rs : Rows (k + h)) :
    (summarize h rs).1 = none ↔ ¬∃ z, Holds rs z := by
  change echelon (eliminate h rs).1 = none ↔ _
  rw [echelon_failure]
  exact not_congr ⟨fun ⟨x, hx⟩ => ⟨_, eliminate_lift h rs x hx⟩,
    fun ⟨z, hz⟩ => ⟨_, eliminate_restrict h rs z hz⟩⟩

/-- Exact payload allowance under zero padding to k augmented rows.
The flag distinguishes failure from the relation defined by zero rows. -/
def bitAllowance (k : Nat) : Nat := 1 + k * (k + 1)

theorem summarize_bitAllowance (h : Nat) (rs : Rows (k + h)) (ts : Rows k)
    (hs : (summarize h rs).1 = some ts) :
    1 + ts.length * (k + 1) ≤ bitAllowance k :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (echelon_length _ _ hs)) _

#print axioms echelon_correct
#print axioms echelon_independent
#print axioms summarize_correct
#print axioms summarize_lift
#print axioms summarize_failure
#print axioms summarize_bitAllowance

end Incidence.AffineRows
