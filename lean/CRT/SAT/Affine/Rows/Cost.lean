module

public import CRT.SAT.Affine.Rows.Semantics
public import CRT.SAT.Affine.Rows.Composition

@[expose] public section

namespace Incidence.AffineRows

/-- Charge logical row inspections, XORs, and writes of augmented-row fields.
These are counts of the individual operations in the source algorithm. -/
structure Charges where
  pivotTests : Nat := 0
  mappedRows : Nat := 0
  xors : Nat := 0
  fieldWrites : Nat := 0
  deriving Repr, DecidableEq

def Charges.add (a b : Charges) : Charges :=
  ⟨a.pivotTests + b.pivotTests, a.mappedRows + b.mappedRows,
    a.xors + b.xors, a.fieldWrites + b.fieldWrites⟩

/-- The number of tests made by the short-circuit pivot search. -/
def pivotTests : Rows (k + 1) → Nat
  | [] => 0
  | r :: rs => if r.leading then 1 else 1 + pivotTests rs

theorem pivotTests_le (rs : Rows (k + 1)) : pivotTests rs ≤ rs.length := by
  induction rs with
  | nil => simp [pivotTests]
  | cons r rs ih =>
    simp only [pivotTests, List.length_cons]
    split <;> omega

def stepCharges (rs : Rows (k + 1)) : Charges :=
  let n := rs.length
  let changed := (rs.filter Row.leading).length
  ⟨pivotTests rs, n, changed * (k + 2), changed * (k + 2) + n * (k + 1)⟩

theorem stepChanges (rs : Rows (k + 1)) :
    (rs.filter Row.leading).length ≤ rs.length := List.length_filter_le _ _

theorem stepCharges_bound (rs : Rows (k + 1)) :
    (stepCharges rs).pivotTests ≤ rs.length ∧
    (stepCharges rs).mappedRows = rs.length ∧
    (stepCharges rs).xors ≤ rs.length * (k + 2) ∧
    (stepCharges rs).fieldWrites ≤ rs.length * (k + 2) + rs.length * (k + 1) :=
  ⟨pivotTests_le rs, rfl, Nat.mul_le_mul_right _ (stepChanges rs),
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (stepChanges rs)) _⟩

@[simp] theorem step_length (rs : Rows (k + 1)) : (step rs).1.length = rs.length :=
  List.length_map _

/-- Exact charges for the elimination steps, before zero-row consistency
checks and lifting retained pivots into the output row format. -/
def eliminationCharges : (h : Nat) → Rows (k + h) → Charges
  | 0, _ => {}
  | h + 1, rs => (stepCharges rs).add (eliminationCharges h (step rs).1)

theorem eliminationCharges_rows (h : Nat) (rs : Rows (k + h)) :
    (eliminationCharges h rs).mappedRows = h * rs.length := by
  induction h with
  | zero => simp [eliminationCharges]
  | succ h ih =>
    simp only [eliminationCharges, Charges.add, stepCharges, ih, step_length, Nat.succ_mul]
    exact Nat.add_comm _ _

theorem eliminationCharges_bound (h : Nat) (rs : Rows (k + h)) (w : Nat) (hw : k + h ≤ w) :
    let c := eliminationCharges h rs
    let n := rs.length
    c.pivotTests ≤ h * n ∧ c.xors ≤ h * (n * (w + 1)) ∧
      c.fieldWrites ≤ h * (n * (w + 1) + n * w) := by
  induction h with
  | zero => simp [eliminationCharges]
  | succ h ih =>
    obtain ⟨hp, hx, hf⟩ := ih (step rs).1 (by omega)
    simp only [step_length] at hp hx hf
    obtain ⟨sp, _, sx, sf⟩ := stepCharges_bound rs
    have ha : (k + h) + 2 ≤ w + 1 := by omega
    have hb : (k + h) + 1 ≤ w := hw
    have hxa := sx.trans (Nat.mul_le_mul_left rs.length ha)
    have hfa := sf.trans (Nat.add_le_add (Nat.mul_le_mul_left rs.length ha)
      (Nat.mul_le_mul_left rs.length hb))
    refine ⟨?_, ?_, ?_⟩
    · simpa only [eliminationCharges, Charges.add, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add sp hp
    · simpa only [eliminationCharges, Charges.add, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add hxa hx
    · change (stepCharges rs).fieldWrites + (eliminationCharges h (step rs).1).fieldWrites ≤ _
      rw [Nat.succ_mul, Nat.add_comm (h * _)]
      exact Nat.add_le_add hfa hf

/-- A dense trace stores a tag per hidden column and the augmented row only
where back substitution uses a pivot. -/
def Trace.fieldCount : Trace k h → Nat
  | .done => 0
  | @Trace.push _ h t p => t.fieldCount + 1 + if p.isSome then k + h + 2 else 0

theorem Trace.fieldCount_bound (t : Trace k h) : t.fieldCount ≤ h * (k + h + 2) := by
  induction t with
  | done => simp [fieldCount]
  | @push h t p ih =>
    simp only [fieldCount]
    have hh : h * (k + h + 2) ≤ h * (k + (h + 1) + 2) :=
      Nat.mul_le_mul_left h (by omega)
    rw [Nat.succ_mul]
    split <;> omega

#print axioms stepCharges_bound
#print axioms eliminationCharges_rows
#print axioms eliminationCharges_bound
#print axioms Trace.fieldCount_bound

end Incidence.AffineRows
