module

public import CRT.Algebraic.Observation.HeatDispatch

/-!
# Does the schedule table pay for itself?

Read `break_even` for the decision, `common_min` and `table_min` for the
competing optima and `affordable` for the resulting resource filtration.
Counts range over all positive integers, with the same count in both halves.
-/

@[expose] public section
noncomputable section
namespace Incidence.HeatAtlas

/-- Cost of the reference count with the single unconditional chart. -/
def fixedBill (e h : ℕ) := 22 + e*33 + h*33

/-- Cost of the two least counts with the less frequent class last. -/
def tableBill (e h : ℕ) := 28 + e*27 + h*34 + min e h

private theorem required (p : Plan) (hp : p.valid) :
    1 ≤ p.count true ∧ 2 ≤ p.count false := by
  obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := witnesses
  have e := (least m).2 (hp m)
  have f := (least n).2 (hp n)
  simp only [quick, decide_eq_true hm, ite_eq_left hm] at e
  simp only [quick, decide_eq_false hn, ite_eq_right hn] at f
  exact ⟨e,f⟩

/-- A common admissible schedule needs the second step on every job. -/
theorem common_min (e h : ℕ) :
    IsLeast {c | ∃ k, (Plan.common k).valid ∧ invoice e h (.common k) = c}
      (fixedBill e h) := by
  constructor
  · exact ⟨2, fun m => safe m, by rw [common_price]; rfl⟩
  · rintro _ ⟨k,hk,rfl⟩
    have l : 2 ≤ k := (required _ hk).2
    rw [common_price, fixedBill]
    have a : 33 ≤ 19+7*k := by omega
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left e a) _)
      (Nat.mul_le_mul_left h a)

/-- The optimal table works in either order. -/
theorem calibrated (b : Bool) : (Plan.split b 1 2).valid := by
  intro m
  by_cases hx : m.x ≤ 1/5
  · rw [Plan.count, quick, decide_eq_true hx, ite_eq_left rfl]
    exact (fast_iff m).mpr hx
  · rw [Plan.count, quick, decide_eq_false hx, ite_eq_right (by decide)]
    exact safe m

/-- Attainment and lower bound, allowing either orientation and all
counts on both branches, even equal counts. -/
theorem table_min (e h : ℕ) :
    IsLeast {c | ∃ b i j, (Plan.split b i j).valid ∧ invoice e h (.split b i j) = c}
      (tableBill e h) := by
  constructor
  · refine ⟨decide (h ≤ e), 1, 2, calibrated _, ?_⟩
    rw [split_price, tableBill]
    by_cases g : h ≤ e
    · simp [g]
    · simp [g, min_eq_left (le_of_not_ge g)]
  · rintro _ ⟨b,i,j,v,rfl⟩
    have w := required _ v
    simp [Plan.count] at w
    rw [split_price, tableBill]
    have a : 27 ≤ 20+7*i := by omega
    have d : 34 ≤ 20+7*j := by omega
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left e a) _)
      (Nat.mul_le_mul_left h d)) (by split <;> omega)

/-- At this accuracy an implementation in the declared class fits a
total budget exactly from the lesser of the two attained prices onward. -/
theorem affordable (e h budget : ℕ) :
    (∃ p : Plan, p.valid ∧ invoice e h p ≤ budget) ↔
      min (fixedBill e h) (tableBill e h) ≤ budget := by
  rw [min_le_iff]
  constructor
  · rintro ⟨(_ | _),v,l⟩
    · exact Or.inl (((common_min e h).2 ⟨_,v,rfl⟩).trans l)
    · exact Or.inr (((table_min e h).2 ⟨_,_,_,v,rfl⟩).trans l)
  · rintro (l | l)
    · obtain ⟨k,v,g⟩ := (common_min e h).1
      exact ⟨.common k,v,g.le.trans l⟩
    · obtain ⟨b,i,j,v,g⟩ := (table_min e h).1
      exact ⟨.split b i j,v,g.le.trans l⟩

/-- Strict saving and exact tie after both one-off and repeated charges. -/
theorem break_even (e h : ℕ) :
    (tableBill e h < fixedBill e h ↔ 6 + e + h + min e h < 7*e) ∧
    (tableBill e h = fixedBill e h ↔ 6 + e + h + min e h = 7*e) := by
  unfold tableBill fixedBill
  omega

end Incidence.HeatAtlas
