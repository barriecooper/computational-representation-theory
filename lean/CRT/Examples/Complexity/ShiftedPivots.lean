module

public import CRT.Execution.Atlases.Dispatch
public import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Exact rational dispatch on consistent readings with at least one nonzero pivot. The
correction and shared validation occur once before either chart is tested.
-/

@[expose] public section

namespace Incidence.ShiftedPivots

open AtlasDispatch

/-- Readings c = a x and d = b (x+1) in two local coordinates. -/
structure Reading where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

def feasible (r : Reading) (x : ℚ) := r.a*x = r.c ∧ r.b*(x+1) = r.d

def domain : Set Reading :=
  {r | (r.a ≠ 0 ∨ r.b ≠ 0) ∧ r.a*(r.d-r.b) = r.b*r.c}

structure Prepared where
  a : ℚ
  b : ℚ
  c : ℚ
  corrected : ℚ
  ok : Bool
  valid : ok = decide (a*corrected = b*c)

def prepare (r : Reading) : Prepared :=
  let y := r.d - r.b
  ⟨r.a,r.b,r.c,y,decide (r.a*y = r.b*r.c),rfl⟩

def first : Chart Prepared ℚ :=
  ⟨fun p => p.ok && decide (p.a ≠ 0),fun p => p.c/p.a,2,1,1,0⟩

def second : Chart Prepared ℚ :=
  ⟨fun p => p.ok && decide (p.b ≠ 0),fun p => p.corrected/p.b,2,1,1,0⟩

def charts := [first,second]

def accepted : Set Prepared := {p | (p.a ≠ 0 ∨ p.b ≠ 0) ∧ p.ok = true}

def value (p : Prepared) := if p.a = 0 then second.eval p else first.eval p

theorem overlap (p : Prepared) (ha : first.test p = true) (hb : second.test p = true) :
    first.eval p = second.eval p := by
  simp [first,second,p.valid] at ha hb
  exact (div_eq_div_iff ha.2 hb.2).mpr (by rw [mul_comm p.c,← ha.1,mul_comm])

theorem implements : Implements charts accepted value := by
  constructor
  · rintro p ⟨ha|hb,h⟩
    · exact ⟨first,by simp [charts],by simp [first,h,ha]⟩
    · exact ⟨second,by simp [charts],by simp [second,h,hb]⟩
  · intro c hc p h
    simp [charts] at hc
    rcases hc with rfl|rfl
    · simp [first] at h
      exact ⟨Or.inl h.2,h.1⟩
    · simp [second] at h
      exact ⟨Or.inr h.2,h.1⟩
  · intro c hc p h
    simp [charts] at hc
    rcases hc with rfl|rfl
    · simp [first] at h
      simp [value,h.2]
    · by_cases ha : p.a = 0
      · simp [value,ha]
      have ho : p.ok = true := (Bool.and_eq_true_iff.mp h).1
      simpa [value,ha] using (overlap p (by simp [first,ha,ho]) h).symm

theorem prepared_domain (r : Reading) : prepare r ∈ accepted ↔ r ∈ domain := by
  simp [accepted,domain,prepare]

theorem solves (r : Reading) (hr : r ∈ domain) (x : ℚ) :
    feasible r x ↔ x = value (prepare r) := by
  obtain ⟨hne,h⟩ := hr
  change r.a*x = r.c ∧ r.b*(x+1) = r.d ↔ x = if r.a = 0 then (r.d-r.b)/r.b else r.c/r.a
  by_cases ha : r.a = 0
  · have hb := hne.resolve_left (not_not.mpr ha)
    rw [ite_eq_left ha,eq_div_iff hb,ha,zero_mul]
    rw [ha,zero_mul] at h
    have hc := (mul_eq_zero.mp h.symm).resolve_left hb
    rw [hc]
    constructor
    · intro hx; linarith [hx.2]
    · intro hx; exact ⟨rfl,by linarith⟩
  · rw [ite_eq_right ha,eq_div_iff ha]
    constructor
    · intro hx; rw [mul_comm,hx.1]
    · intro hx
      refine ⟨(mul_comm _ _).trans hx,?_⟩
      apply mul_left_cancel₀ ha
      rw [← hx] at h
      linarith

theorem total (r : Reading) (x : ℚ) :
    (dispatch (prepare r) charts).1 = some x ↔ r ∈ domain ∧ feasible r x := by
  by_cases h : r ∈ domain
  · rw [implements.total ⟨prepare r,(prepared_domain r).mpr h⟩,solves r h]
    simp [h,eq_comm]
  · rw [implements.outside (mt (prepared_domain r).mp h)]
    simp [h]

/-- The correction costs one subtraction. Shared validation uses two
multiplications and equality. Each test charges comparison and Boolean
conjunction, each accepted evaluator one division. -/
def charged (r : Reading) := 1 + 3 + cost (dispatch (prepare r) charts)

theorem budget (r : Reading) : charged r ≤ 9 :=
  Nat.add_le_add_left (cost_le_worstCharge (prepare r) charts) 4

theorem stored : storage 2 2 charts = ⟨2,0,2,2⟩ := rfl

theorem controls :
    (first.test (prepare ⟨1,2,3,8⟩) = true ∧ second.test (prepare ⟨1,2,3,8⟩) = true) ∧
    charged ⟨1,2,3,8⟩ = 7 ∧ charged ⟨0,2,0,8⟩ = 9 ∧
    (dispatch (prepare ⟨0,2,0,8⟩) charts).1 = some 3 ∧
    (dispatch (prepare ⟨1,2,3,9⟩) charts).1 = none ∧
    (dispatch (prepare ⟨0,0,0,0⟩) charts).1 = none := by
  norm_num [charged,cost,charts,dispatch,prepare,first,second,Event.charge]

end Incidence.ShiftedPivots
