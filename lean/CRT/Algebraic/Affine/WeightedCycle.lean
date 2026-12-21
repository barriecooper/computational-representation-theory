module

public import CRT.Algebraic.Affine.CycleSubdivision
public import CRT.Examples.Foundations.Presentations.RestrictedOverlap

/-!
# A budget for the residual on a cycle

An edge of length two is allowed twice the absolute error of an edge of length one at the
same uniform rate. The invariant total bounds that rate from below. Proportional allocation
attains it. See `CycleHarmonic` for the quadratic price of the same allocation.
-/

@[expose] public section

namespace Incidence.AffineGraph.Cycle

open Linearized Set
open scoped BigOperators

variable {n : ℕ}

/-- Concentrate an entire defect on the closing edge. Integrating the path and subtracting its
gradient puts any cycle in this form. -/
def spike {R : Type} [Zero R] (x : R) : Edges n R := Sum.elim (fun _ => 0) (fun _ => x)

theorem total_spike {R : Type} [CommRing R] (x : R) : total n (spike x) = x := by
  simp [total, spike]

def cycleTotal {R : Type} [CommRing R] (n : ℕ) :
    ((graph n).incidence (R := R)).Z1 →ₗ[R] R :=
  (total n).comp (LinearMap.ker ((graph n).incidence (R := R)).d₁).subtype

theorem cycleTotal_kernel {R : Type} [CommRing R] (n : ℕ) :
    LinearMap.range ((graph n).incidence (R := R)).boundary =
      LinearMap.ker (cycleTotal (R := R) n) := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    exact LinearMap.mem_ker.mpr (total_delta n u)
  · intro h
    have hz : total n z.val = 0 := LinearMap.mem_ker.mp h
    exact ⟨potential n z.val, Subtype.ext (potential_exact n z.val hz)⟩

noncomputable def classTotal {R : Type} [CommRing R] (n : ℕ) :
    ((graph n).incidence (R := R)).H1 ≃ₗ[R] R :=
  (Submodule.quotEquivOfEq _ _ (cycleTotal_kernel n)).trans
    ((cycleTotal n).quotKerEquivOfSurjective fun x =>
      ⟨⟨spike x, LinearMap.mem_ker.mpr rfl⟩, total_spike x⟩)

theorem classTotal_mk {R : Type} [CommRing R] (n : ℕ) (e : Edges n R) :
    classTotal n ((LinearMap.range ((graph n).incidence (R := R)).boundary).mkQ
      ⟨e, LinearMap.mem_ker.mpr rfl⟩) = total n e := rfl

theorem graph_connecting_total (r : Edges n ℝ) (u : Vertices n ℝ) :
    classTotal n ((graph n).classEquiv ((graph n).restricted.connecting
      ((graph n).restricted.localTargets.rangeRestrict ((graph n).lift (u,r))))) =
      total n r := by
  rw [(graph n).connecting_mark, classTotal_mk]

/-- Integrated cochain coordinates are measured relative to the edge lengths. -/
def Weighted (length e : Edges n ℝ) (ε : ℝ) : Prop := ∀ i, ‖e i‖ ≤ length i * ε

theorem total_weighted_bound (length e : Edges n ℝ) {ε : ℝ}
    (h : Weighted length e ε) : ‖total n e‖ ≤ total n length * ε := by
  change ‖(∑ i : Fin n, e (.inl i)) + e (.inr ())‖ ≤ _
  have hs : ‖∑ i : Fin n, e (.inl i)‖ ≤ ∑ i : Fin n, length (.inl i) * ε :=
    (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => h (.inl i))
  refine (norm_add_le ..).trans ((add_le_add hs (h (.inr ()))).trans_eq ?_)
  change (∑ i : Fin n, length (.inl i) * ε) + length (.inr ()) * ε =
    ((∑ i : Fin n, length (.inl i)) + length (.inr ())) * ε
  rw [add_mul, Finset.sum_mul]

theorem total_length_pos (l : Edges n ℝ) (hl : ∀ i, 0 < l i) : 0 < total n l := by
  change 0 < (∑ i : Fin n, l (.inl i)) + l (.inr ())
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => (hl (.inl i)).le) (hl _)

noncomputable def weightedMean (l e : Edges n ℝ) : ℝ := total n e / total n l

/-- Remove the proportional share of the total on each edge before integrating. The remaining
rises close up, so actual heights realize the proposed residual. -/
theorem weighted_potential (l e : Edges n ℝ) (hl : ∀ i, 0 < l i) :
    ∃ u : Vertices n ℝ, e - (graph n).deltaOver u = weightedMean l e • l := by
  have hv : total n (weightedMean l e • l) = total n e := by
    rw [map_smul]
    change total n e / total n l * total n l = total n e
    exact div_mul_cancel₀ _ (total_length_pos l hl).ne'
  have hz : total n (e - weightedMean l e • l) = 0 := by rw [map_sub, hv, sub_self]
  exact ⟨potential n _, by rw [potential_exact n _ hz]; abel⟩

/-- With strictly positive lengths the feasible error rates form a closed upper ray. Its endpoint
is the norm of the mean rise per unit length. -/
theorem weighted_repair_iff (l e : Edges n ℝ) (hl : ∀ i, 0 < l i) (ε : ℝ) :
    (∃ u : Vertices n ℝ, Weighted l (e - (graph n).deltaOver u) ε) ↔
      ‖weightedMean l e‖ ≤ ε := by
  have hp := total_length_pos l hl
  constructor
  · rintro ⟨u, hu⟩
    have h := total_weighted_bound l _ hu
    rw [map_sub, total_delta, sub_zero] at h
    rw [weightedMean, norm_div, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
    simpa only [mul_comm] using h
  · intro h
    obtain ⟨u, hu⟩ := weighted_potential l e hl
    refine ⟨u, fun i => ?_⟩
    rw [hu]
    change ‖weightedMean l e * l i‖ ≤ l i * ε
    rw [norm_mul, Real.norm_of_nonneg (hl i).le, mul_comm ‖weightedMean l e‖]
    exact mul_le_mul_of_nonneg_left h (hl i).le

/-- Infimum of feasible nonnegative residual bounds over all potentials.
The equality below also gives attainment and an explicit class norm. -/
noncomputable def repairInf (l e : Edges n ℝ) : ℝ :=
  sInf {ε | ∃ u : Vertices n ℝ, Weighted l (e - (graph n).deltaOver u) ε}

/-- The smallest weighted maximum error equals the absolute cycle defect divided by total length.
It scales linearly with the defect. Compare the square in `harmonic_energy`. -/
theorem repairInf_eq (l e : Edges n ℝ) (hl : ∀ i, 0 < l i) :
    repairInf l e = ‖total n e‖ / total n l := by
  have he : {ε | ∃ u : Vertices n ℝ, Weighted l (e - (graph n).deltaOver u) ε} =
      Ici ‖weightedMean l e‖ := Set.ext fun ε => weighted_repair_iff l e hl ε
  rw [repairInf, he, csInf_Ici, weightedMean, norm_div, Real.norm_of_nonneg (total_length_pos l hl).le]

noncomputable def classResidual (l : Edges n ℝ) (z : ((graph n).incidence (R := ℝ)).H1) : ℝ :=
  ‖classTotal n z‖ / total n l

/-- Changing representatives by a gradient changes neither the total nor the best attainable
uniform rate. This is a price on classes for a specified length assignment. -/
theorem classResidual_rep (l e : Edges n ℝ) (hl : ∀ i, 0 < l i) :
    classResidual l ((LinearMap.range ((graph n).incidence (R := ℝ)).boundary).mkQ
      ⟨e, LinearMap.mem_ker.mpr rfl⟩) = repairInf l e := by
  rw [classResidual, classTotal_mk, repairInf_eq l e hl]

end Incidence.AffineGraph.Cycle
