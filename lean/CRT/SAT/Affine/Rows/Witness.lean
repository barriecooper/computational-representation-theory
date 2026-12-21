module

public import CRT.SAT.Affine.Rows.Projection
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Recovering hidden bits after affine elimination

With no boundary bits, any consistent collection of pinning equations has the same successful
visible summary. The complete result also stores a lift. Counting hidden assignments measures
how much information an alternative decoder must keep.
-/

@[expose] public section

namespace Incidence.AffineRows

def basis (i : Fin k) : Bits k := fun j => decide (j = i)

@[simp] theorem restrict_basis_last : restrict (basis (Fin.last k)) = fun _ => false := by
  funext i
  simp [restrict, basis, Fin.ne_of_lt (Fin.castSucc_lt_last i)]

@[simp] theorem restrict_basis_cast (i : Fin k) :
    restrict (basis i.castSucc) = basis i := by
  funext j
  simp [restrict, basis]

@[simp] theorem basis_last : basis (Fin.last k) (Fin.last k) = true := by simp [basis]

@[simp] theorem basis_cast_last (i : Fin k) : basis i.castSucc (Fin.last k) = false := by
  simp [basis, (Fin.ne_of_lt (Fin.castSucc_lt_last i)).symm]

theorem Row.eval_zero (r : Row k) : r.eval (fun _ => false) = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [eval_succ, Bool.and_false, restrict, Function.comp_def, ih, Bool.xor_false]

theorem Row.eval_basis (r : Row k) (i : Fin k) : r.eval (basis i) = r.coeff.get i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [eval_succ, restrict_basis_last, eval_zero, basis_last, Bool.and_true, Bool.false_xor,
        leading]
    · simp only [eval_succ, restrict_basis_cast, ih, basis_cast_last, Bool.and_false, Bool.xor_false,
        trim, get_ofFn]

theorem Row.eval_symm (a b : Vector Bool k) (s t : Bool) :
    (Row.mk a s).eval b.get = (Row.mk b t).eval a.get := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [eval_succ, trim, leading]
    have hr (c : Vector Bool (k + 1)) :
        restrict c.get = (Vector.ofFn (fun i : Fin k => c.get i.castSucc)).get := by
      funext i
      exact (get_ofFn _ i).symm
    rw [hr a, hr b, ih, Bool.and_comm]

/-- A unit row fixes one named column to the given bit. -/
def pin (i : Fin k) (b : Bool) : Row k := ⟨Vector.ofFn (basis i), b⟩

@[simp] theorem eval_pin (i : Fin k) (b : Bool) (x : Bits k) : (pin i b).eval x = x i := by
  let a := Vector.ofFn x
  have ha : a.get = x := funext (get_ofFn x)
  rw [← ha]
  unfold pin
  rw [Row.eval_symm _ _ b false]
  change (Row.mk a false).eval (Vector.ofFn (basis i)).get = a.get i
  rw [show (Vector.ofFn (basis i)).get = basis i from funext (get_ofFn (basis i))]
  exact Row.eval_basis _ _

def pinRows (x : Bits h) : Rows h :=
  (List.finRange h).map fun i => pin i (x i)

theorem holds_pinRows (x z : Bits h) : Holds (pinRows x) z ↔ z = x := by
  simp only [Holds, pinRows, List.forall_mem_map, List.mem_finRange, forall_const,
    Row.Holds, eval_pin]
  change (∀ i, z i = x i) ↔ z = x
  exact ⟨funext, fun h i => congrFun h i⟩

/-- With the ordered unit-row presentation supplied, reconstruction can read
one right-hand bit per row instead of building a dense elimination trace. -/
def readPinLabels (rs : Rows h) : List Bool := rs.map Row.rhs

theorem readPinLabels_pinRows (x : Bits h) :
    readPinLabels (pinRows x) = List.ofFn x := by
  simp only [readPinLabels, pinRows, List.map_map, Function.comp_def, pin]
  rw [List.ofFn_eq_map]

/-- At an empty boundary all consistent systems produce exactly the same summary. -/
theorem empty_summary (h : Nat) (rs : Rows (0 + h)) (ok : ∃ z, Holds rs z) :
    (summarize (k := 0) h rs).1 = some [] := by
  have hn := mt (summarize_failure _ _).mp (not_not_intro ok)
  cases he : (summarize (k := 0) h rs).1 with
  | none => exact False.elim (hn he)
  | some ts =>
    have hz := summarize_bitAllowance _ _ _ he
    have hLen : ts.length = 0 := by simpa [bitAllowance] using hz
    rw [List.eq_nil_of_length_eq_zero hLen]

/-- Every prescribed hidden string gives the same empty visible constraint list. The visible
answer alone cannot distinguish even the two possible single-bit witnesses. -/
theorem pin_summary (x : Bits (0 + h)) :
    (summarize (k := 0) h (pinRows x)).1 = some [] :=
  empty_summary h _ ⟨x, (holds_pinRows x x).mpr rfl⟩

/-- The lift component recovers the prescribed string from the unique empty boundary assignment.
Discarding it changes what the result can answer. -/
theorem pin_lift (x : Bits (0 + h)) :
    (summarize (k := 0) h (pinRows x)).2.lift Fin.elim0 = x := by
  apply (holds_pinRows x _).mp
  apply (summarize_lift h (pinRows x) Fin.elim0 ?_).1
  rw [pin_summary]
  simp [Accepts, Holds]

/-- Fixing all hidden bits gives a singleton extension fiber. -/
theorem pinned_fiber_card (x : Bits h) : Nat.card {z // Holds (pinRows x) z} = 1 := by
  let e : {z // Holds (pinRows x) z} ≃ Unit :=
    ⟨fun _ => (), fun _ => ⟨x, (holds_pinRows x x).mpr rfl⟩,
      fun z => Subtype.ext ((holds_pinRows x z.val).mp z.property).symm,
      fun _ => rfl⟩
  rw [Nat.card_congr e]
  simp

/-- With the same empty-boundary summary, a presentation with no rows admits
all Boolean assignments to the hidden columns. -/
theorem free_fiber_card (h : Nat) : Nat.card {z : Bits h // Holds [] z} = 2 ^ h := by
  let e : {z : Bits h // Holds [] z} ≃ Bits h :=
    ⟨Subtype.val, fun z => ⟨z, fun _ h => by cases h⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e]
  simp

/-- With the original rows withheld, any exact uniform lifter needs distinct advice
for all uniquely pinned hidden assignments. The zero-slot summary is constant. -/
theorem lift_advice_bound (h b : Nat) (advice : Bits (0 + h) → Bits b)
    (lift : Option (Rows 0) → Bits b → Bits (0 + h))
    (ok : ∀ x, Holds (pinRows x) (lift (summarize (k := 0) h (pinRows x)).1 (advice x))) :
    h ≤ b := by
  have hi : Function.Injective advice := by
    intro x y he
    have hx := (holds_pinRows x _).mp (ok x)
    have hy := (holds_pinRows y _).mp (ok y)
    rw [pin_summary, he] at hx
    rw [pin_summary] at hy
    exact hx.symm.trans hy
  have hc := Nat.card_le_card_of_injective advice hi
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by simpa using hc)

#print axioms pin_summary
#print axioms pin_lift
#print axioms lift_advice_bound

end Incidence.AffineRows
