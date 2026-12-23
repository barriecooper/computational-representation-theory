module

public import CRT.Algebraic.Observation.TripleOffers
import Mathlib.Tactic.FinCases

/-!
# Density failure and shared calibration costs

Labels 0, 1, 2, 3 denote A, B, C, D. The first three form the
density counterexample. The fourth allows a change in the optimum
without changing any of the original readings or singleton prices.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three.Design.Tariff
open Module Batches Finset

/-- A and B are triples. C is free. D is the scale-three triple. -/
def point : Fin 4 → Plane := ![![1,1],![2,2],![-2/7,-11/7],![3,3]]

/-- The full scalar rank of the selected J observations. -/
def R := rank (offer point)

/-- The free seed has three distinct coordinates but shares A's Q. -/
theorem geometry : D (point 2) ≠ 0 ∧ Q (point 0) = 6 ∧ Q (point 1) = 24 ∧
    Q (point 2) = 6 ∧ Q (point 3) = 54 := by
  norm_num [point,D,Q]

private theorem single (i : Fin 4) (x : ℂ) (a : x ≠ 0) (b : point i = ![x,x]) :
    R {i} = 2 := by
  let T := observe (fun _ : Unit => ![x,x])
  have e : (read (offer point) {i}).ker = T.ker := by
    rw [read_offer]
    ext u
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    unfold T
    simp [vanish,b]
  have h := (read (offer point) {i}).finrank_range_add_finrank_ker
  rw [e] at h
  have j := T.finrank_range_add_finrank_ker
  have k : finrank ℂ T.range = 2 := triple_rank x a
  unfold R rank
  omega

private theorem six {s : Finset (Fin 4)} (h : Recovers point s) : R s = 6 := by
  unfold R rank
  rw [read_offer,LinearMap.finrank_range_of_inj h,dims.2]

/-- The C orbit succeeds with B or D. -/
theorem winners : Recovers point {1,2} ∧ Recovers point {2,3} := by
  constructor
  · apply sound
    left
    refine ⟨2,1,by decide,geometry.1,?_,by norm_num [point,Q]⟩
    intro e
    norm_num [point] at e
  apply sound
  left
  refine ⟨2,3,rfl,geometry.1,?_,by norm_num [point,Q]⟩
  intro e
  simpa [point] using congrFun e 0

private theorem same {s : Finset (Fin 4)} (h : 2 ∈ s) (m : s ⊆ {0,2}) : R s = 4 := by
  unfold R rank
  rw [read_offer]
  apply four _ ⟨2,h⟩ geometry.1
  rintro ⟨i,a⟩ _
  have b := m a
  simp only [mem_insert,mem_singleton] at b
  rcases b with rfl|rfl <;> norm_num [point,Q]

/-- The common blind plane is present even on the union AC. -/
theorem missed (z : Plane) :
    read (offer point) {0,2} ((-6 : ℂ) • z,0,z) = 0 := by
  rw [read_offer]
  apply blind
  rintro ⟨i,a⟩ _
  simp only [mem_insert,mem_singleton] at a
  rcases a with rfl|rfl <;> norm_num [point,Q]

private theorem pair_le (i j : Fin 4) : R {i,j} ≤ R {i} + R {j} := by
  have a := diminishing (offer point) (empty_subset ({j} : Finset (Fin 4))) i
  rw [Batches.empty,add_zero] at a
  exact a

/-- All nonempty ranks in the original three-offer problem. -/
theorem table :
    R {0} = 2 ∧ R {1} = 2 ∧ R {2} = 4 ∧ R {0,1} = 4 ∧ R {0,2} = 4 ∧
    R {1,2} = 6 ∧ R {0,1,2} = 6 := by
  have a := single 0 1 (by norm_num) rfl
  have b := single 1 2 (by norm_num) rfl
  have c := same (s := {2}) (by decide) (by decide)
  have d := same (s := {0,2}) (by decide) (by decide)
  have e := six winners.1
  have f := six (s := {0,1,2}) (extend point (by decide) winners.1)
  refine ⟨a,b,c,?_,d,e,f⟩
  have h := pair_le 0 1
  have m := diminishing (offer point)
    (show ({0} : Finset (Fin 4)) ⊆ {0,1} by decide) 2
  change R {2,0,1} + R {0} ≤ R {2,0} + R {0,1} at m
  rw [show ({2,0,1} : Finset (Fin 4)) = {0,1,2} by decide,
    show ({2,0} : Finset (Fin 4)) = {0,2} by decide] at m
  omega

/-- Strict density comparisons by cross multiplication. A wins first,
then B beats C and the last batch is still necessary. -/
theorem density :
    R {1} * 2 < R {0} * 4 ∧ R {2} * 2 < R {0} * 5 ∧
    (R {0,2} - R {0}) * 4 < (R {0,1} - R {0}) * 5 ∧
    R {0,1} < 6 ∧ R {0,1,2} = 6 := by
  obtain ⟨a,b,c,d,e,_,f⟩ := table
  rw [a,b,c,d,e,f]
  decide

/-- Every recovering set includes at least two among B,C,D. -/
theorem cuts (s : Finset (Fin 4)) (h : Recovers point s) :
    ({1,2} : Finset (Fin 4)) ⊆ s ∨ ({1,3} : Finset (Fin 4)) ⊆ s ∨
      ({2,3} : Finset (Fin 4)) ⊆ s := by
  obtain ⟨a,_,_,b,c,_,_⟩ := table
  have d := single 3 3 (by norm_num) rfl
  have p := pair_le 0 3
  have fail (t : Finset (Fin 4)) (e : R t ≤ 4) : ¬ s ⊆ t := by
    intro sub
    have := six (extend point sub h)
    omega
  have x := fail {0,1} (by omega)
  have y := fail {0,2} (by omega)
  have z := fail {0,3} (by omega)
  have cover (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  simp only [Finset.subset_iff,mem_insert,mem_singleton] at x y z
  push Not at x y z
  obtain ⟨i,m,n⟩ := x
  obtain ⟨j,o,q⟩ := y
  obtain ⟨k,r,u⟩ := z
  simp only [insert_subset_iff,singleton_subset_iff]
  have hi := cover i
  have hj := cover j
  have hk := cover k
  grind

/-- Independent whole-batch prices. -/
def bill (s : Finset (Fin 4)) := ∑ i ∈ s, (![2,4,5,6] : Fin 4 → ℕ) i

/-- The greedy purchase costs eleven. BC attains nine even against
the enlarged catalogue. -/
theorem additive_optimum :
    bill {0,1,2} = 11 ∧ bill {1,2} = 9 ∧
    ∀ s, Recovers point s → 9 ≤ bill s := by
  have m {s t : Finset (Fin 4)} (h : s ⊆ t) : bill s ≤ bill t :=
    Finset.sum_le_sum_of_subset h
  refine ⟨by norm_num [bill],by norm_num [bill],?_⟩
  intro s h
  rcases cuts s h with a|a|a <;> apply le_trans _ (m a) <;> norm_num [bill]

/-- Calibration permissions. The fourth package includes all five keys
of C. The triple protocols A and B use separate keys. -/
def keys : Fin 4 → Finset ℕ := ![{6,7},{8,9,10,11},range 5,range 6]

/-- Pay once per activated permission. -/
def shared (s : Finset (Fin 4)) := (s.biUnion keys).card

/-- All four singleton prices survive. CD now costs six and BC nine.
The lower bound holds against every recovering subfamily. -/
theorem shared_optimum :
    (∀ i, shared {i} = bill {i}) ∧ shared {2,3} = 6 ∧ shared {1,2} = 9 ∧
    ∀ s, Recovers point s → 6 ≤ shared s := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> decide
  · decide
  · decide
  intro s h
  rcases cuts s h with a|a|a <;> apply le_trans _ (union_price keys a) <;> decide

end Incidence.Three.Design.Tariff
