module

public import CRT.Examples.Complexity.AtlasDispatch
public import CRT.Execution.Atlases.Composition

@[expose] public section

namespace Incidence.AtlasExamples

open Set Polynomial AtlasDispatch CRT.Escape

theorem half_error (n x : ℕ) : dist (1 / 2 : ℚ) (pulse n x) = 1 / 2 := by
  rw [Rat.dist_eq, show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num]
  by_cases hx : x = n
  · simp only [pulse, hx, ite_true, Rat.cast_one]
    rw [abs_of_nonpos (by linarith)]
    linarith
  · simp only [pulse, hx, ite_false, Rat.cast_zero, sub_zero]
    rw [abs_of_nonneg (by positivity)]

theorem half_budget (n : ℕ) :
    (polynomialClass.approximate (1 / 2)).Within (domain n) (pulse n) 0 :=
  ⟨C (1 / 2 : ℚ), ⟨fun _ => 1 / 2, fun _ _ => eval_C, fun x _ => (half_error n x).le⟩,
    (natDegree_C _).le⟩

theorem half_threshold {n : ℕ} (hn : 0 < n) (ε : ℝ) :
    (polynomialClass.approximate ε).Within (domain n) (pulse n) 0 ↔ 1 / 2 ≤ ε := by
  constructor
  · rintro ⟨p, ⟨g, hg, he⟩, hp⟩
    have hC := eq_C_of_natDegree_le_zero (p := p) hp
    have hgn := hg n (show n ≤ n from le_rfl)
    have hg0 := hg 0 (show 0 ≤ n from Nat.zero_le n)
    rw [hC, eval_C] at hgn hg0
    have h₀ := he 0 (show 0 ≤ n from Nat.zero_le n)
    have h₁ := he n (show n ≤ n from le_rfl)
    have heq : g n = g 0 := hgn.symm.trans hg0
    rw [heq] at h₁
    have h := (dist_triangle (pulse n 0) (g 0) (pulse n n)).trans
      (add_le_add (dist_comm (pulse n 0) (g 0) ▸ h₀) h₁)
    rw [show pulse n 0 = 0 by simp [pulse, hn.ne'.symm],
      show pulse n n = 1 by simp [pulse],
      show dist (0 : ℚ) 1 = 1 by norm_num [Rat.dist_eq]] at h
    linarith
  · exact fun h => polynomialClass.approximate_mono h le_rfl (half_budget n)

theorem half_escape :
    filtrationLocus observeIndex
      (fun k => {n | (polynomialClass.approximate (1 / 2)).Within (domain n) (pulse n) k}) = ∅ := by
  apply (filtrationLocus_eq_empty_iff_uniform_budget observeIndex
    (fun _ _ h _ ht => (polynomialClass.approximate (1 / 2)).within_mono ht h)).mpr
  exact ⟨0, eq_univ_of_forall half_budget⟩

/-- Both chart references return the same stored literal. The tests still
certify domain membership and are charged separately. -/
def halfTable (n : ℕ) : Table :=
  ⟨#[.below n, .equal n], #[.literal (1 / 2)], [(0, 0), (1, 0)]⟩

theorem halfTable_implements (n : ℕ) :
    Implements (halfTable n).expanded (domain n) (fun _ => 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases lt_or_eq_of_le (show x ≤ n from hx) with h | h
    · exact ⟨(halfTable n).chart (⟨0, by simp [halfTable]⟩, ⟨0, by simp [halfTable]⟩), by simp [Table.expanded, halfTable],
        by simpa [Table.chart, halfTable, Test.run] using h⟩
    · exact ⟨(halfTable n).chart (⟨1, by simp [halfTable]⟩, ⟨0, by simp [halfTable]⟩), by simp [Table.expanded, halfTable],
        by simpa [Table.chart, halfTable, Test.run] using h⟩
  · intro c hc x ht
    simp only [Table.expanded, halfTable, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · have h : x < n := by simpa [Table.chart, Test.run] using ht
      exact h.le
    · have h : x = n := by simpa [Table.chart, Test.run] using ht
      exact h.le
  · intro c hc x _
    simp only [Table.expanded, halfTable, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rfl

theorem halfTable_error (n : ℕ) (x : domain n) :
    ((halfTable n).run x.val).1 = some (1 / 2) ∧ dist (1 / 2 : ℚ) (pulse n x.val) ≤ 1 / 2 := by
  rw [Table.run_eq]
  exact ⟨(halfTable_implements n).total x, (half_error n x.val).le⟩

theorem halfTable_control :
    (halfTable 3).run 3 =
      (some (1 / 2), [.tested false 2, .tested true 2, .evaluated 2]) ∧
    (halfTable 3).run 4 = (none, [.tested false 2, .tested false 2]) ∧
    (halfTable 3).storedWords = 10 := ⟨rfl, rfl, rfl⟩

theorem halfTable_runtime_bound (n x : ℕ) : cost ((halfTable n).run x) ≤ 6 := by
  rw [Table.run_eq]
  exact cost_le_worstCharge x (halfTable n).expanded

def repeatedTable : Table :=
  ⟨#[.below 4], #[.literal 1], List.replicate 4 (0, 0)⟩

/-- Explicit sharing of the two instructions pays eight reference entries
and stores four instruction words. Expansion stores sixteen instruction words. -/
theorem repeatedTable_control :
    repeatedTable.storedWords = 12 ∧
    (storage 0 0 repeatedTable.expanded).tests +
      (storage 0 0 repeatedTable.expanded).evaluators = 16 ∧
    cost (repeatedTable.run 4) = 8 := ⟨rfl, rfl, rfl⟩

def halfCheck : List (Chart ℚ ℚ) :=
  [⟨fun x => decide (x = 1 / 2), fun _ => 1, 1, 1, 2, 2⟩]

/-- The endpoint needs a rejected first test. Flattening repeats the left
stage work across pairs and charges a larger supplied bound on each pair. -/
theorem concrete_series :
    (series (halfTable 3).expanded halfCheck 3).1 = some 1 ∧
    cost (series (halfTable 3).expanded halfCheck 3) = 8 ∧
    cost (dispatch 3 (flatten (halfTable 3).expanded halfCheck)) = 13 ∧
    series (halfTable 3).expanded
      [⟨fun _ => false, fun _ => (1 : ℚ), 1, 1, 1, 2⟩] 3 =
      (none, [.tested false 2, .tested true 2, .evaluated 2, .tested false 1]) :=
  by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | rfl | decide +kernel

/-- Quantize the identity on a grid with n blocks of width m. -/
def gridDomain (n m : ℕ) : Set ℕ := {x | x < n * m}

def gridValue (m : ℕ) (x : ℕ) : ℚ := ((x / m * m : ℕ) : ℚ)

theorem grid_error {m : ℕ} (hm : 0 < m) (x : ℕ) :
    dist (gridValue m x) (x : ℚ) ≤ (m : ℝ) := by
  have he : ((x / m * m : ℕ) : ℝ) + ((x % m : ℕ) : ℝ) = (x : ℝ) := by
    exact_mod_cast Nat.div_add_mod' x m
  have ht : ((x % m : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast Nat.mod_lt x hm
  rw [Rat.dist_eq, gridValue, Rat.cast_natCast, Rat.cast_natCast, abs_of_nonpos (by linarith)]
  linarith

noncomputable def gridAtlas (n m : ℕ) (hm : 0 < m) :
    (polynomialClass.approximate (m : ℝ)).Atlas (Fin n) (gridDomain n m) (fun x => (x : ℚ)) where
  patch j := {x | x / m = j.val}
  subset j x hx := (Nat.div_lt_iff_lt_mul hm).mp ((show x / m = j.val from hx) ▸ j.isLt)
  cover x hx := ⟨⟨x / m, (Nat.div_lt_iff_lt_mul hm).mpr hx⟩, rfl⟩
  template j := C ((j.val * m : ℕ) : ℚ)
  realizes j := by
    refine ⟨fun _ => ((j.val * m : ℕ) : ℚ), fun _ _ => eval_C, ?_⟩
    intro x hx
    simpa only [gridValue, show x / m = j.val from hx] using grid_error hm x

theorem grid_accounting (n m : ℕ) (hm : 0 < m) :
    (gridAtlas n m hm).chartCount = n ∧ (gridAtlas n m hm).maxChart = 0 ∧
    polynomialClass.Within (gridDomain n m) (fun x => (x : ℚ)) 1 := by
  refine ⟨Fintype.card_fin n, Nat.eq_zero_of_le_zero (((gridAtlas n m hm).maxChart_le_iff 0).mpr ?_), ?_⟩
  · intro j
    exact (natDegree_C ((j.val * m : ℕ) : ℚ)).le
  · exact ⟨X, fun _ _ => eval_X, natDegree_X.le⟩

/-- Pointwise constant patches for the identity do not give a uniform
budget-zero single polynomial on the unbounded grid. -/
theorem no_uniform_constant (ε : ℝ) :
    ¬ (polynomialClass.approximate ε).Within univ (fun x => (x : ℚ)) 0 := by
  rintro ⟨p, ⟨g, hg, he⟩, hp⟩
  have hC := eq_C_of_natDegree_le_zero (p := p) hp
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ε)
  have hgn := hg n (mem_univ n)
  have hg0 := hg 0 (mem_univ 0)
  rw [hC, eval_C] at hgn hg0
  have heq : g n = g 0 := hgn.symm.trans hg0
  have h₀ := he 0 (mem_univ 0)
  have h₁ := he n (mem_univ n)
  rw [heq] at h₁
  have h := (dist_triangle (0 : ℚ) (g 0) (n : ℚ)).trans
    (add_le_add (dist_comm (0 : ℚ) (g 0) ▸ h₀) h₁)
  have hd : dist (0 : ℚ) (n : ℚ) = (n : ℝ) := by
    rw [Rat.dist_eq, Rat.cast_zero, Rat.cast_natCast, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  rw [hd] at h
  linarith

/-- A target in the budget-zero closure excluded by every exact template. -/
def positiveConstants : WitnessClass Unit ℝ where
  Template := {r : ℝ // 0 < r}
  cost _ := 0
  realizes r D f := ∀ x ∈ D, r.val = f x
  restrict h hr := fun x hx => hr x (h hx)
  congr h hr := fun x hx => (hr x hx).trans (h hx)

theorem positive_accuracy_no_exact :
    (∀ ε : ℝ, 0 < ε → (positiveConstants.approximate ε).Within univ (fun _ => 0) 0) ∧
      ¬ positiveConstants.Within univ (fun _ => 0) 0 := by
  constructor
  · intro ε he
    refine ⟨⟨ε / 2, by positivity⟩,
      ⟨fun _ => ε / 2, fun _ _ => rfl, fun _ _ => ?_⟩, le_rfl⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    linarith
  · rintro ⟨r, hr, _⟩
    exact r.property.ne' (hr () (mem_univ ()))

end Incidence.AtlasExamples
