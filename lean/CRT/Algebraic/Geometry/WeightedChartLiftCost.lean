module

public import CRT.Algebraic.Geometry.WeightedChartOrder
public import CRT.Algebraic.Programs.FilteredSpans

/-!
# Cost of supplying weighted chart coordinates

The repeated square bank pays for its products once and permits affine
reuse in the lifted chart. Start with `repeated_square_coordinate`.
-/

@[expose] public section

namespace Incidence.WeightedChart

open MvPolynomial
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms

/-- Successive shared squares supply the first coordinate raised to a power of two. -/
theorem repeated_square_coordinate (m : ℕ) :
    ∃ p : Program 2 m, X 0 ^ (2 ^ m) ∈ p.span := by
  induction m with
  | zero => exact ⟨Program.empty, by simpa using (Program.empty : Program 2 0).input_mem 0⟩
  | succ m ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨f, hf⟩ := (p.mem_span_iff _).mp hp
    refine ⟨p.push f f, ?_⟩
    rw [pow_succ, Nat.mul_two, pow_add, ← hf]
    exact p.product_mem f f

private theorem transverse_one : transverse 1 = AlgHom.id ℂ (Polynomials 2) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [transverse, aeval_X]

/-- Supplying the powered transverse coordinate costs exactly the
additional m products for the specified full readout tuple. -/
theorem firstProjection_lifted_power_exact (m : ℕ) :
    (∃ p : TupleProgram 2 (2 ^ m + m) (Fin (2 ^ m + 1)),
      ∀ i, p.output i = transverse (2 ^ m) (firstProjection (2 ^ m) i)) ∧
    ∀ t (p : TupleProgram 2 t (Fin (2 ^ m + 1))),
      (∀ i, p.output i = transverse (2 ^ m) (firstProjection (2 ^ m) i)) → 2 ^ m + m ≤ t := by
  constructor
  · obtain ⟨source, hs⟩ := repeated_square_coordinate m
    obtain ⟨target, ht⟩ := (firstProjection_exact (2 ^ m)).1
    have hcoord (i : Fin 2) : transverse (2 ^ m) (X i) ∈ source.span := by
      fin_cases i
      · simpa [transverse, aeval_X] using hs
      · simpa [transverse, aeval_X] using source.input_mem 1
    obtain ⟨p, _, hp⟩ := replay_substitution source (transverse (2 ^ m)) hcoord target.program
    have hout (i : Fin (2 ^ m + 1)) : transverse (2 ^ m) (firstProjection (2 ^ m) i) ∈ p.span :=
      hp _ ((target.program.mem_span_iff _).mpr ⟨target.readout i, congrFun ht i⟩)
    have h := tuple_of_mem_span p _ hout
    rw [Nat.add_comm] at h
    obtain ⟨q, hq⟩ := h
    exact ⟨q, congrFun hq⟩
  · intro t p hp
    cases m with
    | zero =>
      have h : p.output = firstProjection 1 := funext fun i => by
        simpa [transverse_one] using hp i
      exact (firstProjection_exact 1).2 _ p h
    | succ m =>
      have hn : 1 < (2 : ℕ) ^ (m + 1) := one_lt_pow₀ (by decide) (Nat.succ_ne_zero m)
      simpa only [Nat.clog_pow 2 (m + 1) (by decide)] using firstProjection_lifted_lower hn p hp

theorem firstProjection_lifted_span_exact (m : ℕ) :
    let F := fun i => transverse (2 ^ m) (firstProjection (2 ^ m) i)
    let W := Submodule.span ℂ (Set.range F)
    FilteredProductSpans.Attainable 2 (2 ^ m + m) W ∧
      ∀ b, FilteredProductSpans.Attainable 2 b W → 2 ^ m + m ≤ b := by
  dsimp only
  obtain ⟨⟨p, hp⟩, hl⟩ := firstProjection_lifted_power_exact m
  constructor
  · exact (FilteredProductSpans.attainable_tuple_span_iff _).mpr ⟨_, le_rfl, p, funext hp⟩
  · intro b hb
    obtain ⟨t, ht, q, hq⟩ := (FilteredProductSpans.attainable_tuple_span_iff _).mp hb
    exact (hl t q (congrFun hq)).trans ht

/-- The coefficient space of a whole readout span survives transverse
substitution, at the scaled exponent. -/
theorem transverse_coefficient_space {n : ℕ} (hn : 0 < n) (j : ℕ)
    (W : Submodule ℂ (Polynomials 2)) :
    (W.map (transverse n).toLinearMap).map (transverseCoefficient (n * j)) =
      W.map (transverseCoefficient j) := by
  rw [← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro p
  exact coefficient_transverse hn p j

/-- The surviving coefficient space bounds the budget of the transported
span, even if a different program is chosen to witness attainability. -/
theorem transverse_span_budget {n j : ℕ} (hn : 0 < n)
    (W : Submodule ℂ (Polynomials 2))
    (h : FilteredProductSpans.Attainable 2 b (W.map (transverse n).toLinearMap))
    {k : ℕ} (hk : 2 ^ k < n * j) :
    Module.finrank ℂ (W.map (transverseCoefficient j)) ≤ b - k := by
  rw [← transverse_coefficient_space hn j W]
  apply FilteredProductSpans.attainable_projected_finrank h _ k
  intro f hf
  change (finSuccEquiv ℂ 1 f).coeff (n * j) = 0
  by_contra hne
  have hd := totalDegree_coeff_finSuccEquiv_add_le f (n * j) hne
  omega

end Incidence.WeightedChart
