module

public import CRT.Algebraic.Affine.WeightedRepair
public import CRT.Algebraic.Affine.RestrictedMatching

/-!
# From a connecting class to a weighted cycle price
Compare graph_connecting_total with classResidual_rep.
-/

@[expose] public section

namespace Incidence.AffineGraph.Cycle

open Linearized Set
open scoped BigOperators

variable {n : ℕ}

/-- Concentrate an entire defect on the closing edge. Integrating the path and subtracting its
gradient puts any cycle in this form. -/
def spike {R : Type} [Zero R] (x : R) : Edges n R := Sum.elim (fun _ => 0) (fun _ => x)

/-- Reading the total recovers the closing-edge defect. -/
theorem total_spike {R : Type} [CommRing R] (x : R) : total n (spike x) = x := by
  simp [total, spike]

/-- Sum edge coordinates on the cocycle submodule. -/
def cycleTotal {R : Type} [CommRing R] (n : ℕ) :
    ((graph n).incidence (R := R)).Z1 →ₗ[R] R :=
  (total n).comp (LinearMap.ker ((graph n).incidence (R := R)).d₁).subtype

/-- The kernel of the total consists exactly of gradients. -/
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

/-- Total defect identifies the incidence quotient with the coefficient ring. -/
noncomputable def classTotal {R : Type} [CommRing R] (n : ℕ) :
    ((graph n).incidence (R := R)).H1 ≃ₗ[R] R :=
  (Submodule.quotEquivOfEq _ _ (cycleTotal_kernel n)).trans
    ((cycleTotal n).quotKerEquivOfSurjective fun x =>
      ⟨⟨spike x, LinearMap.mem_ker.mpr rfl⟩, total_spike x⟩)

/-- Evaluate the class coordinate on a representative. -/
theorem classTotal_mk {R : Type} [CommRing R] (n : ℕ) (e : Edges n R) :
    classTotal n ((LinearMap.range ((graph n).incidence (R := R)).boundary).mkQ
      ⟨e, LinearMap.mem_ker.mpr rfl⟩) = total n e := rfl

/-- Read the connecting obstruction as the total of the original marks. -/
theorem graph_connecting_total (r : Edges n ℝ) (u : Vertices n ℝ) :
    classTotal n ((graph n).classEquiv ((graph n).restricted.connecting
      ((graph n).restricted.localTargets.rangeRestrict ((graph n).lift (u,r))))) =
      total n r := by
  rw [(graph n).connecting_mark, classTotal_mk]

/-- Absolute class coordinate per unit total length. -/
noncomputable def classResidual (l : Edges n ℝ) (z : ((graph n).incidence (R := ℝ)).H1) : ℝ :=
  ‖classTotal n z‖ / total n l

/-- Changing representatives by a gradient changes neither the total nor the best attainable
uniform rate. This is a price on classes for a specified length assignment. -/
theorem classResidual_rep (l e : Edges n ℝ) (hl : ∀ i, 0 < l i) :
    classResidual l ((LinearMap.range ((graph n).incidence (R := ℝ)).boundary).mkQ
      ⟨e, LinearMap.mem_ker.mpr rfl⟩) = repairInf l e := by
  rw [classResidual, classTotal_mk, repairInf_eq l e hl]

end Incidence.AffineGraph.Cycle
