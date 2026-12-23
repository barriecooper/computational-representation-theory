module

public import CRT.Algebraic.Observation.BatchRank

/-!
# A three-halves bound for two-row density cover

Order a comparison cover once. Charge each comparison item by its
residual contribution after its predecessors. Twice the harmonic
numbers at zero, one and two are 0, 2 and 3. Their weighted sum pays
for every greedy step, including when the selected item is outside
the comparison cover.
-/

@[expose] public section
noncomputable section
namespace Incidence.Batches
open Finset
variable {I V W : Type} [DecidableEq I] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
  (F : I → V →ₗ[ℂ] W) (p : I → ℕ)

/-- Increase in observed rank from one batch. -/
def gain (s : Finset I) (i : I) := rank F (insert i s) - rank F s

private theorem falls {s t : Finset I} (h : s ⊆ t) (i : I) :
    gain F t i ≤ gain F s i := by
  unfold gain
  have := diminishing F h i
  omega

private def weight (d : ℕ) := if d = 0 then 0 else if d = 1 then 2 else 3

private theorem charge {a b x y : ℕ} (h : x ≤ 2) (e : y ≤ x) (c : a*x ≤ b) :
    2*a*x + b*weight y ≤ 2*a*y + b*weight x := by
  obtain rfl|rfl|rfl : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  all_goals
    obtain rfl|rfl|rfl : y = 0 ∨ y = 1 ∨ y = 2 := by omega
    all_goals norm_num [weight] at *
    all_goals omega

private def potential (s : Finset I) : List I → ℕ
  | [] => 0
  | i :: l => p i * weight (gain F s i) + potential (insert i s) l

private theorem pays (s : Finset I) (j : I) (l : List I)
    (small : ∀ i ∈ l, rank F {i} ≤ 2)
    (best : ∀ i ∈ l, p j * gain F s i ≤ gain F s j * p i)
    (t : Finset I) (sub : s ⊆ t)
    (cover : ∀ u, t ⊆ u → (∀ i ∈ l, i ∈ u) → gain F u j = 0) :
    2*p j*gain F t j + gain F s j * potential F p (insert j t) l ≤
      gain F s j * potential F p t l := by
  induction l generalizing t with
  | nil => simp [potential,cover t (Subset.refl _) (by simp)]
  | cons i l ih =>
    simp only [List.forall_mem_cons] at small best
    have k := ih small.2 best.2 (insert i t) (sub.trans (subset_insert _ _)) (by
      intro u m h
      exact cover u ((subset_insert _ _).trans m)
        (List.forall_mem_cons.mpr ⟨m (mem_insert_self _ _),h⟩))
    have x : gain F t i ≤ 2 := by
      have a := falls F (empty_subset t) i
      simpa [gain,empty] using a.trans (show gain F ∅ i ≤ 2 by
        simpa [gain,empty] using small.1)
    have c := charge x (falls F (subset_insert j t) i)
      ((Nat.mul_le_mul_left (p j) (falls F sub i)).trans best.1)
    have eq : gain F t j + gain F (insert j t) i =
        gain F t i + gain F (insert i t) j := by
      have a := mono F (subset_insert j t)
      have b := mono F (subset_insert i t)
      have d := mono F (subset_insert i (insert j t))
      have e := mono F (subset_insert j (insert i t))
      unfold gain
      rw [insert_comm i j] at d ⊢
      omega
    have z := congrArg (fun n => 2*p j*n) eq
    simp only [potential,insert_comm i j,Nat.mul_add,← Nat.mul_assoc] at k z ⊢
    omega

/-- Density scan from a current set at accumulated further cost c.
The pool is independently purchasable. Stop at its full rank. -/
inductive Scan (pool : Finset I) : Finset I → ℕ → Prop
  | done (s) (h : rank F s = rank F pool) : Scan pool s 0
  | buy (s j c) (m : j ∈ pool) (pos : 0 < gain F s j)
      (best : ∀ i ∈ pool, p j * gain F s i ≤ gain F s j * p i)
      (rest : Scan pool (insert j s) c) : Scan pool s (p j + c)

/-- Against any spanning comparison list of batches of rank at most
two, density greedy pays at most three halves of its additive price.
For positive prices the cross products compare ordinary densities. -/
theorem three_halves (pool : Finset I) (l : List I)
    (small : ∀ i ∈ l, rank F {i} ≤ 2) (allowed : ∀ i ∈ l, i ∈ pool)
    (full : rank F l.toFinset = rank F pool)
    {s : Finset I} {c : ℕ} (run : Scan F p pool s c) :
    2*c ≤ 3*(l.map p).sum := by
  have bound : 2*c ≤ potential F p s l := by
    induction run with
    | done => simp
    | buy t j c m pos best _ ih =>
      have a := pays F p t j l small (fun i h => best i (allowed i h)) t (Subset.refl _) (by
        intro u _ h
        have e : l.toFinset ⊆ u := fun i q => h i (List.mem_toFinset.mp q)
        have b := mono F (show insert j l.toFinset ⊆ pool from
          insert_subset m (fun i q => allowed i (List.mem_toFinset.mp q)))
        have d := falls F e j
        unfold gain at *
        omega)
      rw [Nat.mul_comm (2*p j),← Nat.mul_add] at a
      have := Nat.le_of_mul_le_mul_left a pos
      rw [Nat.mul_add]
      omega
  apply bound.trans
  clear run bound full
  induction l generalizing s with
  | nil => simp [potential]
  | cons i l ih =>
    simp only [List.forall_mem_cons] at small allowed
    have a := ih small.2 allowed.2 (s := insert i s)
    have b : p i * weight (gain F s i) ≤ p i * 3 := by
      apply Nat.mul_le_mul_left
      unfold weight
      split_ifs <;> decide
    simp only [potential,List.map_cons,List.sum_cons,Nat.mul_add]
    omega

end Incidence.Batches
