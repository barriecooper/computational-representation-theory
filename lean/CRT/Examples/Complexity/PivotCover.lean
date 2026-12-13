module

public import CRT.Examples.Complexity.FinitePivots
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Incidence.FinitePivots

open AtlasDispatch
variable {n m : ℕ}

abbrev Pivot (n : ℕ) := (Fin n → ℚ) →ₗ[ℚ] ℚ

/-- Force one marked linear combination of the equations. -/
def localValue (l : Pivot n) (r : Reading n) := l (prepare r).y / l r.a

theorem local_solves (l : Pivot n) (r : Reading n) (hr : r ∈ domain n)
    (hl : l r.a ≠ 0) (x : ℚ) : feasible r x ↔ x = localValue l r := by
  have H (v : ℚ) (hv : feasible r v) : v = localValue l r := by
    have he : (prepare r).y = v • r.a := by
      funext i
      rw [← (corrected r v).mp hv i,mul_comm]; rfl
    rw [localValue,he,map_smul,smul_eq_mul,mul_div_cancel_right₀ _ hl]
  obtain ⟨y,hy,_⟩ := hr
  exact ⟨H x,fun h => (h.trans (H y hy).symm).symm ▸ hy⟩

def Covers (l : Fin m → Pivot n) : Prop :=
  ∀ r ∈ domain n, ∃ i, l i r.a ≠ 0

theorem covers_iff (l : Fin m → Pivot n) :
    Covers l ↔ Function.Injective (LinearMap.pi l) := by
  constructor
  · intro h
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    by_contra hn
    let r : Reading n := ⟨a,0,0⟩
    have hr : r ∈ domain n := by
      rw [accepted]
      refine ⟨consistent _ 0 (by intro i; simp [r]),?_⟩
      by_contra! hz
      exact hn (funext hz)
    obtain ⟨i,hi⟩ := h r hr
    exact hi (congrFun ha i)
  · intro h r hr
    obtain ⟨j,hj⟩ := pivot r hr
    by_contra! hz
    have he : LinearMap.pi l r.a = LinearMap.pi l 0 := by
      rw [map_zero]; exact funext hz
    exact hj (congrFun (h he) j)

theorem least_cover (n : ℕ) : IsLeast {m | ∃ l : Fin m → Pivot n, Covers l} n := by
  refine ⟨⟨fun i => LinearMap.proj i,fun r hr => pivot r hr⟩,?_⟩
  rintro m ⟨l,h⟩
  simpa using LinearMap.finrank_le_finrank_of_injective ((covers_iff l).mp h)

theorem no_single (hn : 2 ≤ n) (l : Pivot n) :
    ∃ r ∈ domain n, l r.a = 0 := by
  by_contra! h
  have he := (least_cover n).2 (show 1 ∈ _ from ⟨fun _ => l,fun r hr => ⟨0,h r hr⟩⟩)
  omega

/-- Allowing a pivot depending on the reading changes the comparison. -/
def denominator (a : Fin n → ℚ) : ℚ := ∑ i, a i ^ 2

def global (p : Prepared n) : Option ℚ :=
  let d := denominator p.a
  if p.ok && decide (d ≠ 0) then some ((∑ i, p.a i * p.y i) / d) else none

theorem denominator_ne (a : Fin n → ℚ) : denominator a ≠ 0 ↔ ∃ i, a i ≠ 0 := by
  constructor
  · intro h
    by_contra! hz
    simp [denominator,hz] at h
  · rintro ⟨i,hi⟩
    exact ne_of_gt (Finset.sum_pos' (fun j _ => sq_nonneg (a j))
      ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩)

theorem same_output (r : Reading n) : global (prepare r) = (dispatch (prepare r) (charts n)).1 := by
  have hg : ((prepare r).ok && decide (denominator (prepare r).a ≠ 0)) = true ↔
      r ∈ domain n := by rw [Bool.and_eq_true_iff,decide_eq_true_eq,denominator_ne,accepted]; rfl
  unfold global
  dsimp only
  split
  · rename_i h
    have hr := hg.mp h
    obtain ⟨x,hx,_⟩ := (show ∃! x, feasible r x from hr)
    rw [(total r x).mpr ⟨hr,hx⟩]
    congr 1
    apply (div_eq_iff (denominator_ne r.a |>.mpr (pivot r hr))).mpr
    unfold denominator
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← (corrected r x).mp hx i]
    change r.a i * (r.a i * x) = _
    ring
  · rename_i h
    cases he : (dispatch (prepare r) (charts n)).1 with
    | none => rfl
    | some x => exact (h (hg.mpr ((total r x).mp he).1)).elim

/-- Same shared validation. Accumulate two dot products from zero,
charge a guard (comparison and conjunction) and at most one division. -/
def globalBudget (n : ℕ) := shared n + (4*n + 3)

theorem compare_budget (r : Reading n) : charged r < globalBudget n := by
  have h := budget r
  unfold globalBudget
  omega

theorem controls :
    let a : Reading 3 := ⟨![0,0,2],![0,1,2],![0,0,10]⟩
    let b : Reading 3 := ⟨![1,1,0],![0,1,2],![3,5,0]⟩
    (dispatch (prepare a) (charts 3)).1 = some 3 ∧ charged a = shared 3 + 7 ∧
    (dispatch (prepare b) (charts 3)).1 = none ∧
    (dispatch (prepare (⟨0,0,0⟩ : Reading 3)) (charts 3)).1 = none := by
  have h : List.finRange 3 = [0,1,2] := by decide
  norm_num [charged,charts,prepare,validate,h,dispatch,cost,chart,Event.charge]

/-- An arbitrary order of fixed tests can be forced to miss the first
n-1 denominators, even on a consistent reading. -/
theorem forced_misses (l : Fin m → Pivot (n+1)) (hl : Covers l) :
    ∃ r ∈ domain (n+1), ∀ i : Fin m, i.val < n → l i r.a = 0 := by
  have hm : n+1 ≤ m := (least_cover (n+1)).2 ⟨l,hl⟩
  let u := Fin.castLE (show n ≤ m by omega)
  have h : ¬ Covers (l ∘ u) := by
    intro h
    exact Nat.not_succ_le_self n ((least_cover _).2 ⟨_,h⟩)
  unfold Covers at h
  push Not at h
  obtain ⟨r,hr,he⟩ := h
  exact ⟨r,hr,fun i hi => he ⟨i.val,hi⟩⟩

theorem attained (n : ℕ) :
    ∃ r ∈ domain (n+1), charged r = shared (n+1) + (2*(n+1)+1) := by
  let r : Reading (n+1) := ⟨Pi.single (Fin.last n) 1,0,0⟩
  have ho := consistent r 0 (by intro i; simp [r])
  have hn : r.a (Fin.last n) ≠ 0 := by simp [r]
  refine ⟨r,(accepted r).mpr ⟨ho,_,hn⟩,?_⟩
  let pre := ((List.finRange n).map Fin.castSucc).map chart
  have hh (c) (hc : c ∈ pre) : c.test (prepare r) = false := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    simp [chart,prepare,r,Pi.single_apply,Fin.castSucc_ne_last]
  have hl : (chart (Fin.last n)).test (prepare r) = true :=
    Bool.and_eq_true_iff.mpr ⟨ho,decide_eq_true hn⟩
  have hpre : (pre.map Chart.testCharge).sum = 2*n := by
    have aux (l : List (Fin (n+1))) : ((l.map chart).map Chart.testCharge).sum = 2*l.length := by
      induction l with
      | nil => simp
      | cons i l ih =>
        rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.length_cons]
        change 2 + _ = _
        omega
    simpa [pre] using aux ((List.finRange n).map Fin.castSucc)
  unfold charged charts
  rw [List.finRange_succ_last,List.map_append,List.map_cons,List.map_nil,
    dispatch_hit_cost _ pre _ [] hh hl,hpre]
  change _ + (2*n + 2 + 1) = _
  omega

/-- On a hit the global expression accumulates both dot products.
On a miss the numerator and division are skipped. -/
def globalCharge (r : Reading n) :=
  shared n + (2*n + 2 + if (global (prepare r)).isSome then 2*n+1 else 0)

theorem global_upper (r : Reading n) : globalCharge r ≤ globalBudget n := by
  unfold globalCharge globalBudget
  split <;> omega

theorem success_cost (r : Reading n) (h : r ∈ domain n) :
    globalCharge r = globalBudget n ∧ charged r < globalCharge r := by
  obtain ⟨x,hx,_⟩ := (show ∃! x, feasible r x from h)
  have he : globalCharge r = globalBudget n := by
    unfold globalCharge globalBudget
    rw [same_output,(total r x).mpr ⟨h,hx⟩]
    simp only [Option.isSome_some,ite_true]
    omega
  exact ⟨he,he.symm ▸ compare_budget r⟩

end Incidence.FinitePivots
