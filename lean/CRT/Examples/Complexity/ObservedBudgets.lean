module

public import CRT.Complexity.QuantitativeEscape
public import CRT.Examples.Execution.EventErasureExamples

@[expose] public section

namespace Incidence.Instrumentation.EventErasure.Examples

open CRT.Escape Set

def fullDiagonalCharge (n : ℕ) : ℕ :=
  ((exampleProgram n).fullCost (weights n) n n).total

def occurrenceDiagonalCharge (n : ℕ) : ℕ :=
  ((exampleProgram n).compileCosted occurrences (weights n) count n n 0).2.total

/-- At width and horizon n, both actual tariffs control the other
polynomially. The counter observation agrees by the existing operational
compiler theorem. -/
theorem diagonal_charge_polynomial_controls :
    PolynomialControl fullDiagonalCharge occurrenceDiagonalCharge id ∧
      PolynomialControl occurrenceDiagonalCharge fullDiagonalCharge id := by
  constructor
  · refine ⟨1, 2, fun n => ?_⟩
    simp only [fullDiagonalCharge, occurrenceDiagonalCharge, id_eq, full_total,
      compiled_occurrence_total, one_mul]
    simp only [pow_two, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    rw [show (10 * n) * (10 * n) = 100 * (n * n) by
      calc
        _ = (10 * 10) * (n * n) := by ac_rfl
        _ = _ := rfl]
    omega
  · refine ⟨2, 1, fun n => ?_⟩
    simp only [fullDiagonalCharge, occurrenceDiagonalCharge, id_eq, full_total,
      compiled_occurrence_total, pow_one]
    simp only [Nat.mul_add]
    omega

/-- The quadratic full tariff cannot be recovered from the linear
occurrence tariff by any affine natural-valued bound. -/
theorem fullDiagonalCharge_not_affine :
    ¬ ∃ a b : ℕ, ∀ n, fullDiagonalCharge n ≤ a * occurrenceDiagonalCharge n + b := by
  rintro ⟨a, b, h⟩
  let n := 10 * a + b + 1
  have hh := h n
  simp only [fullDiagonalCharge, occurrenceDiagonalCharge, full_total,
    compiled_occurrence_total] at hh
  have hn : 0 < n := by dsimp [n]; omega
  have hbn : b < n := by dsimp [n]; omega
  have han : 10 * a + 1 ≤ n + 6 := by dsimp [n]; omega
  have hm := Nat.mul_le_mul_left n han
  rw [Nat.mul_add, Nat.mul_one] at hm
  have hc : n * (10 * a) = a * (10 * n) := by ac_rfl
  rw [hc] at hm
  omega

def fullOneTickCharge (width : ℕ) : ℕ :=
  ((exampleProgram width).fullCost (weights width) 1 1).total

def occurrenceOneTickCharge (width : ℕ) : ℕ :=
  ((exampleProgram width).compileCosted occurrences (weights width) count 1 1 0).2.total

def oneTickObservation (width : ℕ) : ℕ × ℕ :=
  ((exampleProgram width).compileCosted occurrences (weights width) count 1 1 0).1

/-- The compiled and projected-full executions agree, for every width. -/
theorem one_tick_matched (width : ℕ) :
    oneTickObservation width =
      runObserved (exampleProgram width).full.step
        (count.project (Packet.project occurrences)) 1 1 0 ∧
      oneTickObservation width = (0, 1) :=
  ⟨congrArg Prod.fst (compiled_occurrence_profile width 1 0), rfl⟩

theorem one_tick_no_rank_reflection :
    ¬ Controls fullOneTickCharge occurrenceOneTickCharge id := by
  intro h
  obtain ⟨l, hl⟩ := h 10
  have ht : l < fullOneTickCharge l := by simp [fullOneTickCharge, full_total]
  have hc := hl l ht
  simp [occurrenceOneTickCharge, compiled_occurrence_total] at hc

theorem one_tick_charge_loci :
    locus oneTickObservation fullOneTickCharge = {(0, 1)} ∧
      locus oneTickObservation occurrenceOneTickCharge = ∅ := by
  constructor
  · apply Subset.antisymm
    · apply (iInter_subset (closedTail oneTickObservation fullOneTickCharge) 0).trans
      apply closure_minimal _ isClosed_singleton
      rintro _ ⟨n, _, rfl⟩
      exact (one_tick_matched n).2
    · apply singleton_subset_iff.mpr
      apply mem_iInter.mpr
      intro k
      apply subset_closure
      exact ⟨k, by simp [tail, fullOneTickCharge, full_total], (one_tick_matched k).2⟩
  · exact locus_eq_empty_of_bounded _ ⟨10, fun n => by simp [occurrenceOneTickCharge, compiled_occurrence_total]⟩

end Incidence.Instrumentation.EventErasure.Examples
