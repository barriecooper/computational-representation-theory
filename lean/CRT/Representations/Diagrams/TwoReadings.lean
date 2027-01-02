module

public import CRT.Representations.Diagrams.Installation

/-! # Individually affordable experiments can cost more together

The first plane in a split pairing is invisible to its own probes. External
vectors read the two coordinates and their sum. With prices two, three and
four, `single` prices detection of each state and `joint` prices recovery
of all three readings. The argument works over any field, including the
binary field.
-/

@[expose] public section
noncomputable section
namespace Incidence.Diagrams.TwoReadings
open Installation

/-- The three externally supplied directions. -/
inductive Label
  | first | second | both
  deriving DecidableEq

open Label

/-- The supplied menu has no other labels. -/
instance : Fintype Label := ⟨{first, second, both}, by intro j; cases j <;> simp⟩

/-- A price per installed direction. -/
def tariff : Label → ℕ
  | first => 2
  | second => 3
  | both => 4

variable (k : Type) [Field k]

/-- The symmetric pairing between two copies of the coordinate plane. -/
def splitForm : ((k × k) × (k × k)) →ₗ[k] ((k × k) × (k × k)) →ₗ[k] k :=
  LinearMap.mk₂ k (fun x y =>
    x.1.1 * y.2.1 + x.1.2 * y.2.2 + x.2.1 * y.1.1 + x.2.2 * y.1.2)
    (by intros; simp [add_mul]; ac_rfl)
    (by intros; simp [mul_add, mul_assoc])
    (by intros; simp [mul_add]; ac_rfl)
    (by intros; simp [mul_add, mul_left_comm])

/-- The experiment can use either slot as the state. -/
theorem symmetric (x y : (k × k) × (k × k)) : splitForm k x y = splitForm k y x := by
  simp only [splitForm, LinearMap.mk₂_apply]
  ac_rfl

/-- The entire first plane is in the radical of the restriction. -/
theorem hidden (x y : k × k) : splitForm k (x, 0) (y, 0) = 0 := by
  simp [splitForm]

/-- The supplied external vectors are in the second plane. -/
def direction : Label → k × k
  | first => (1,0)
  | second => (0,1)
  | both => (1,1)

/-- Two coordinate readings and their sum. -/
def row : Label → Module.Dual k (k × k)
  | first => LinearMap.fst k k k
  | second => LinearMap.snd k k k
  | both => LinearMap.fst k k k + LinearMap.snd k k k

/-- Each row is the stated ambient experiment restricted to the first plane. -/
theorem implemented (j : Label) (x : k × k) :
    splitForm k (x,0) (0,direction k j) = row k j x := by
  cases j <;> simp [splitForm, row, direction]

/-- Exact installation threshold for revealing one specified hidden state. -/
theorem single (x : k × k) (b : ℕ) :
    (∃ s, bill tariff s ≤ b ∧ ∃ j ∈ s, row k j x ≠ 0) ↔
      (2 ≤ b ∧ x.1 ≠ 0) ∨ (3 ≤ b ∧ x.2 ≠ 0) := by
  rw [exposure]
  constructor
  · rintro ⟨j, hj, hn⟩
    cases j with
    | first => exact .inl ⟨hj, hn⟩
    | second => exact .inr ⟨hj, hn⟩
    | both =>
      by_cases hx : x.1 = 0
      · exact .inr ⟨le_trans (by decide : 3 ≤ 4) hj, by simpa [row, hx] using hn⟩
      · exact .inl ⟨le_trans (by decide : 2 ≤ 4) hj, hx⟩
  · rintro (⟨hb,hx⟩ | ⟨hb,hy⟩)
    · exact ⟨first,hb,hx⟩
    · exact ⟨second,hb,hy⟩

-- No single row suffices. Each misses a difference detected by another row.
private theorem another {s : Finset Label} (h : Serves (row k) s) (j : Label) :
    ∃ i ∈ s, i ≠ j := by
  by_contra hn
  have only (i) (hi : i ∈ s) : i = j := by
    by_contra ne
    exact hn ⟨i, hi, ne⟩
  have detect (x : k × k) (zero : row k j x = 0) (l : Label) : row k l x = 0 := by
    rw [← (row k l).map_zero]
    exact h x 0 (fun i hi => by rw [only i hi, map_zero, zero]) l
  cases j with
  | first => exact one_ne_zero (detect (0,1) rfl second)
  | second => exact one_ne_zero (detect (1,0) rfl first)
  | both => exact one_ne_zero (detect (1,-1) (by simp [row]) first)

/-- Every joint transcript preserving the full observations costs at least
five. Installing the two coordinate probes attains five. -/
theorem joint (b : ℕ) :
    (∃ s, bill tariff s ≤ b ∧ Serves (row k) s) ↔ 5 ≤ b := by
  constructor
  · rintro ⟨s, hb, h⟩
    obtain ⟨i, hi, _⟩ := another k h first
    obtain ⟨j, hj, hji⟩ := another k h i
    have sub : ({j,i} : Finset Label) ⊆ s :=
      Finset.insert_subset hj (Finset.singleton_subset_iff.mpr hi)
    apply le_trans _ ((Finset.sum_le_sum_of_subset (f := tariff) sub).trans hb)
    rw [Finset.sum_pair hji]
    cases j <;> cases i <;> first | contradiction | decide
  · intro hb
    refine ⟨{first,second}, ?_, ?_⟩
    · rw [bill, Finset.sum_pair (by decide : first ≠ second)]
      exact hb
    · intro x y h j
      have he : x = y := Prod.ext (h first (by simp)) (h second (by simp))
      rw [he]

/-- The budget-four menu makes every label individually available without
admitting a joint installation that preserves the full observations. -/
theorem separate :
    (∀ j, tariff j ≤ 4) ∧ ¬ ∃ s, bill tariff s ≤ 4 ∧ Serves (row k) s := by
  rw [joint]
  exact ⟨fun j => by cases j <;> decide, by decide⟩

end Incidence.Diagrams.TwoReadings
