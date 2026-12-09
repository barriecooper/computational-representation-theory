module

public import CRT.SAT.Affine.Results.Expressivity

@[expose] public section

namespace Incidence.AffineRows

abbrev Bits (k : Nat) := Fin k → Bool

structure Row (k : Nat) where
  coeff : Vector Bool k
  rhs : Bool

abbrev Rows (k : Nat) := List (Row k)

theorem Row.ext {r p : Row k} (hc : r.coeff = p.coeff) (hr : r.rhs = p.rhs) : r = p := by
  cases r
  cases p
  cases hc
  cases hr
  rfl

@[simp] theorem get_ofFn (f : Fin k → Bool) (i : Fin k) : (Vector.ofFn f).get i = f i := by
  exact Vector.getElem_ofFn i.isLt

def restrict (x : Bits (k + 1)) : Bits k := x ∘ Fin.castSucc

def extend (x : Bits k) (b : Bool) : Bits (k + 1) := Fin.lastCases b x

@[simp] theorem restrict_extend (x : Bits k) (b : Bool) : restrict (extend x b) = x := by
  funext i
  simp [restrict, extend]

@[simp] theorem extend_last (x : Bits k) (b : Bool) : extend x b (Fin.last k) = b := by
  simp [extend]

theorem extend_restrict (x : Bits (k + 1)) : extend (restrict x) (x (Fin.last k)) = x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [extend, restrict]

def Row.trim (r : Row (k + 1)) : Row k :=
  ⟨Vector.ofFn (fun i => r.coeff.get i.castSucc), r.rhs⟩

def Row.leading (r : Row (k + 1)) : Bool := r.coeff.get (Fin.last k)

def Row.lift (r : Row k) : Row (k + 1) := ⟨Vector.ofFn (extend r.coeff.get false), r.rhs⟩

def Row.add (r p : Row k) : Row k :=
  ⟨Vector.ofFn (fun i => r.coeff.get i ^^ p.coeff.get i), r.rhs ^^ p.rhs⟩

/-- Scan the dense coefficient vector once, with a running XOR bit. -/
def Row.eval (r : Row k) (x : Bits k) : Bool :=
  Fin.foldl k (fun acc i => acc ^^ (r.coeff.get i && x i)) false

theorem Row.eval_succ (r : Row (k + 1)) (x : Bits (k + 1)) :
    r.eval x = (r.trim.eval (restrict x) ^^ (r.leading && x (Fin.last k))) := by
  simp only [eval, Fin.foldl_succ_last, trim, get_ofFn, leading, restrict, Function.comp_apply]

def Row.Holds (r : Row k) (x : Bits k) : Prop := r.eval x = r.rhs

def Holds (rs : Rows k) (x : Bits k) : Prop := ∀ r ∈ rs, r.Holds x

def test (rs : Rows k) (x : Bits k) : Bool := rs.all fun r => r.eval x == r.rhs

theorem test_correct (rs : Rows k) (x : Bits k) : test rs x = true ↔ Holds rs x := by
  simp [test, Holds, Row.Holds]

private theorem xor_mul (a b c : Bool) : ((a ^^ b) && c) = ((a && c) ^^ (b && c)) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem xor_shuffle (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem xor_cancel (a b c : Bool) : (a ^^ c) = (b ^^ c) ↔ a = b := by
  cases a <;> cases b <;> cases c <;> decide

private theorem xor_solve (a b : Bool) : (a ^^ (a ^^ b)) = b := by
  cases a <;> cases b <;> decide

theorem Row.trim_add (r p : Row (k + 1)) : (r.add p).trim = r.trim.add p.trim := by
  refine Row.ext ?_ ?_
  on_goal 2 => rfl
  apply Vector.ext
  intro i hi
  change (r.add p).trim.coeff.get ⟨i, hi⟩ = (r.trim.add p.trim).coeff.get ⟨i, hi⟩
  simp [trim, add]

theorem Row.leading_add (r p : Row (k + 1)) :
    (r.add p).leading = (r.leading ^^ p.leading) := by
  simp [leading, add]

theorem Row.eval_add (r p : Row k) (x : Bits k) :
    (r.add p).eval x = (r.eval x ^^ p.eval x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [eval_succ, trim_add, ih, leading_add, xor_mul]
    exact xor_shuffle _ _ _ _

theorem Row.add_holds (r p : Row k) {x : Bits k} (hp : p.Holds x) :
    (r.add p).Holds x ↔ r.Holds x := by
  unfold Holds at *
  rw [eval_add, hp]
  exact xor_cancel _ _ _

theorem Row.holds_trim (r : Row (k + 1)) (h : r.leading = false) (x : Bits (k + 1)) :
    r.trim.Holds (restrict x) ↔ r.Holds x := by
  simp [Holds, eval_succ, h, trim]

theorem Row.eval_lift (r : Row k) (x : Bits (k + 1)) :
    r.lift.eval x = r.eval (restrict x) := by
  have h : r.lift.leading = false := by
    unfold lift leading
    simpa only [get_ofFn] using extend_last r.coeff.get false
  have ht : r.lift.trim = r := by
    refine Row.ext ?_ ?_
    on_goal 2 => rfl
    apply Vector.ext
    intro i hi
    change r.lift.trim.coeff.get ⟨i, hi⟩ = r.coeff.get ⟨i, hi⟩
    simp only [lift, trim, get_ofFn]
    exact congrFun (restrict_extend r.coeff.get false) ⟨i, hi⟩
  simp only [eval_succ, ht, h, Bool.false_and, Bool.xor_false]

theorem Row.holds_lift (r : Row k) (x : Bits (k + 1)) :
    r.lift.Holds x ↔ r.Holds (restrict x) := by
  unfold Holds
  rw [eval_lift]
  rfl



/-- If a pivot exists, cancel the last column in every row before dropping it.
The pivot row itself becomes a zero row. -/
def cancel (p : Option (Row (k + 1))) (r : Row (k + 1)) : Row (k + 1) :=
  match p with
  | some pivot => if r.leading then r.add pivot else r
  | none => r

def pivot (rs : Rows (k + 1)) : Option (Row (k + 1)) := rs.find? Row.leading

def step (rs : Rows (k + 1)) : Rows k × Option (Row (k + 1)) :=
  let p := pivot rs
  (rs.map fun r => (cancel p r).trim, p)

/-- The free last column is set to zero. A pivot determines it uniquely. -/
def back (p : Option (Row (k + 1))) (x : Bits k) : Bits (k + 1) :=
  extend x (match p with
    | none => false
    | some r => r.trim.eval x ^^ r.rhs)

@[simp] theorem restrict_back (p : Option (Row (k + 1))) (x : Bits k) :
    restrict (back p x) = x := restrict_extend _ _

theorem pivot_some {rs : Rows (k + 1)} {p : Row (k + 1)} (h : pivot rs = some p) :
    p ∈ rs ∧ p.leading = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

theorem pivot_none {rs : Rows (k + 1)} (h : pivot rs = none) {r : Row (k + 1)} (hr : r ∈ rs) :
    r.leading = false := Bool.eq_false_iff.mpr ((List.find?_eq_none.mp h) r hr)

theorem step_correct (rs : Rows (k + 1)) (x : Bits (k + 1)) :
    Holds (step rs).1 (restrict x) ∧
      (∀ p ∈ (step rs).2, p.Holds x) ↔ Holds rs x := by
  constructor
  · rintro ⟨ht, hp⟩ r hr
    have hc := ht _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
    cases h : pivot rs with
    | none =>
      exact (r.holds_trim (pivot_none h hr) x).mp (by simpa [cancel, h] using hc)
    | some p =>
      have hpx := hp p (by simp [step, h])
      by_cases hl : r.leading = true
      · have hz : (r.add p).leading = false := by
          simp [Row.leading_add, hl, (pivot_some h).2]
        exact (r.add_holds p hpx).mp (((r.add p).holds_trim hz x).mp
          (by simpa [cancel, h, hl] using hc))
      · have hz : r.leading = false := Bool.eq_false_iff.mpr hl
        exact (r.holds_trim hz x).mp (by simpa [cancel, h, hz] using hc)
  · intro hx
    constructor
    · intro q hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      have hrx := hx r hr
      cases h : pivot rs with
      | none =>
        simpa [cancel, h] using (r.holds_trim (pivot_none h hr) x).mpr hrx
      | some p =>
        by_cases hl : r.leading = true
        · have hz : (r.add p).leading = false := by
            simp [Row.leading_add, hl, (pivot_some h).2]
          simpa [cancel, h, hl] using ((r.add p).holds_trim hz x).mpr
            ((r.add_holds p (hx p (pivot_some h).1)).mpr hrx)
        · have hz : r.leading = false := Bool.eq_false_iff.mpr hl
          simpa [cancel, h, hz] using (r.holds_trim hz x).mpr hrx
    · intro p hp
      have h : pivot rs = some p := by simpa [step] using hp
      exact hx p (pivot_some h).1

theorem back_correct (rs : Rows (k + 1)) (x : Bits k) (hx : Holds (step rs).1 x) :
    Holds rs (back (step rs).2 x) := by
  apply (step_correct rs _).mp
  refine ⟨by simpa only [restrict_back] using hx, ?_⟩
  intro p hp
  have he : pivot rs = some p := by simpa [step] using hp
  have he' : (step rs).2 = some p := he
  simp only [Row.Holds, Row.eval_succ, restrict_back, (pivot_some he).2, Bool.true_and]
  rw [show back (step rs).2 x (Fin.last k) = (p.trim.eval x ^^ p.rhs) by
    rw [he']; exact extend_last _ _]
  exact xor_solve _ _

theorem step_project (rs : Rows (k + 1)) (x : Bits k) :
    Holds (step rs).1 x ↔ ∃ z, Holds rs z ∧ restrict z = x := by
  constructor
  · exact fun hx => ⟨back (step rs).2 x, back_correct rs x hx, restrict_back _ _⟩
  · rintro ⟨z, hz, rfl⟩
    exact ((step_correct rs z).mpr hz).1

end Incidence.AffineRows
