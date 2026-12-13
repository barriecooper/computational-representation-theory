module

public import CRT.Execution.Atlases.Dispatch
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Ring

@[expose] public section

namespace Incidence.FinitePivots

open AtlasDispatch
variable {n m : ℕ}

structure Reading (n : ℕ) where
  a : Fin n → ℚ
  shift : Fin n → ℚ
  c : Fin n → ℚ

def feasible (r : Reading n) (x : ℚ) := ∀ i, r.a i * (x + r.shift i) = r.c i

def domain (n : ℕ) : Set (Reading n) := {r | ∃! x, feasible r x}

structure Prepared (n : ℕ) where
  a : Fin n → ℚ
  y : Fin n → ℚ
  ok : Bool

def validate (a y : Fin n → ℚ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => decide (a i * y j = a j * y i)

def prepare (r : Reading n) : Prepared n :=
  let table := Vector.ofFn fun i => r.c i - r.a i * r.shift i
  let y := fun i : Fin n => table[i]
  ⟨r.a,y,validate r.a y⟩

def chart (i : Fin n) : Chart (Prepared n) ℚ :=
  ⟨fun p => p.ok && decide (p.a i ≠ 0),fun p => p.y i / p.a i,2,1,1,0⟩

def charts (n : ℕ) := (List.finRange n).map chart

theorem corrected (r : Reading n) (x : ℚ) :
    feasible r x ↔ ∀ i, r.a i * x = (prepare r).y i := by
  unfold feasible
  apply forall_congr'
  intro i
  rw [mul_add]
  simp [prepare,eq_sub_iff_add_eq]

theorem validation (r : Reading n) : (prepare r).ok = true ↔
    ∀ i j, r.a i * (prepare r).y j = r.a j * (prepare r).y i := by
  simp [prepare,validate]

theorem consistent (r : Reading n) (x : ℚ) (hx : feasible r x) :
    (prepare r).ok = true := by
  rw [validation]
  intro i j
  rw [← (corrected r x).mp hx i,← (corrected r x).mp hx j]
  ring

theorem hit (r : Reading n) (i : Fin n) (hi : (chart i).test (prepare r) = true) :
    ∀ x, feasible r x ↔ x = (chart i).eval (prepare r) := by
  obtain ⟨h,h'⟩ := Bool.and_eq_true_iff.mp hi
  have hn : r.a i ≠ 0 := of_decide_eq_true h'
  intro x
  rw [corrected]
  change _ ↔ x = (prepare r).y i / r.a i
  rw [eq_div_iff hn,mul_comm x]
  refine ⟨fun hx => hx i,fun hx j => mul_left_cancel₀ hn ?_⟩
  rw [mul_left_comm,hx,(validation r).mp h]

theorem pivot (r : Reading n) (hr : r ∈ domain n) : ∃ i, r.a i ≠ 0 := by
  by_contra! h
  obtain ⟨x,hx,hu⟩ := hr
  have ha (y : ℚ) : feasible r y := by
    intro i
    simpa [h i] using hx i
  exact zero_ne_one ((hu 0 (ha 0)).trans (hu 1 (ha 1)).symm)

theorem accepted (r : Reading n) :
    r ∈ domain n ↔ (prepare r).ok = true ∧ ∃ i, r.a i ≠ 0 := by
  constructor
  · intro h
    have hp := pivot r h
    obtain ⟨x,hx,_⟩ := h
    exact ⟨consistent r x hx,hp⟩
  · rintro ⟨h,i,hi⟩
    have ht := hit r i (Bool.and_eq_true_iff.mpr ⟨h,decide_eq_true hi⟩)
    exact ⟨_,(ht _).mpr rfl,fun x hx => (ht x).mp hx⟩

theorem overlap (r : Reading n) (i j : Fin n)
    (hi : (chart i).test (prepare r) = true) (hj : (chart j).test (prepare r) = true) :
    (chart i).eval (prepare r) = (chart j).eval (prepare r) :=
  (hit r j hj _).mp ((hit r i hi _).mpr rfl)

theorem total (r : Reading n) (x : ℚ) :
    (dispatch (prepare r) (charts n)).1 = some x ↔ r ∈ domain n ∧ feasible r x := by
  by_cases h : r ∈ domain n
  · obtain ⟨ho,i,hi⟩ := (accepted r).mp h
    have ht : (chart i).test (prepare r) = true :=
      Bool.and_eq_true_iff.mpr ⟨ho,decide_eq_true hi⟩
    have he : (dispatch (prepare r) (charts n)).1 = some ((chart i).eval (prepare r)) := by
      apply dispatch_correct_of_accepts _ _ (fun _ => (chart i).eval (prepare r))
      · exact ⟨chart i,by simp [charts],ht⟩
      · intro c hc hh
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
        exact overlap r j i hh ht
    rw [he,hit r i ht]
    simp [h,eq_comm]
  · have he : (dispatch (prepare r) (charts n)).1 = none := by
      apply (dispatch_none_iff ..).mpr
      intro c hc
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
      cases ht : (chart j).test (prepare r)
      · rfl
      · obtain ⟨ho,hj⟩ := Bool.and_eq_true_iff.mp ht
        exact (h ((accepted r).mpr ⟨ho,j,of_decide_eq_true hj⟩)).elim
    simp [he,h]

/-- Two operations per corrected entry and up to four per ordered pair,
plus one Boolean fold per outer iteration. -/
def shared (n : ℕ) := 2*n + 4*n*n + n

def charged (r : Reading n) := shared n + cost (dispatch (prepare r) (charts n))

theorem budget (r : Reading n) : charged r ≤ shared n + (2*n+1) := by
  have aux (l : List (Fin n)) : worstCharge (l.map chart) ≤ 2*l.length+1 := by
    induction l with
    | nil => simp [worstCharge]
    | cons i l ih =>
      rw [List.map_cons,worstCharge,List.length_cons]
      change 2 + max 1 _ ≤ _
      omega
  exact Nat.add_le_add_left ((cost_le_worstCharge _ _).trans
    (by simpa [charts] using aux (List.finRange n))) _

theorem stored (n : ℕ) : storage n (n+1) (charts n) = ⟨n,0,n,n+1⟩ := by
  have h (l : List (Fin n)) : storage n (n+1) (l.map chart) = ⟨l.length,0,n,n+1⟩ := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp [storage] at ih ⊢
      simp [chart,ih,Nat.add_comm]
  simpa [charts] using h (List.finRange n)

end Incidence.FinitePivots
