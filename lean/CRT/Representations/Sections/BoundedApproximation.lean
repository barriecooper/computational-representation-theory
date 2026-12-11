module

public import CRT.Representations.Sections.Approximation
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

@[expose] public section

namespace Incidence.WitnessClass

open Set
open scoped BoundedContinuousFunction

variable {A B : Type*} [TopologicalSpace A] [PseudoMetricSpace B]
variable (C : WitnessClass A B)

def boundedImage (D : Set A) (k : ℕ) : Set (D →ᵇ B) :=
  {u | (fun x => u x) ∈ C.observableImage D k}

/-- A bounded target makes every uniformly close approximant bounded on D.
Continuity of the budget-k observables is a separate hypothesis. -/
theorem bounded_closure_iff (D : Set A) (f : A → B) (k : ℕ) (target : D →ᵇ B)
    (ht : ∀ x : D, target x = f x.val)
    (continuousRealizations : ∀ g, C.Within D g k → Continuous (fun x : D => g x.val)) :
    (∀ ε : ℝ, 0 < ε → (C.approximate ε).Within D f k) ↔
      target ∈ closure (C.boundedImage D k) := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε he
    obtain ⟨t, ⟨g, hg, herr⟩, hk⟩ := h (ε / 2) (by positivity)
    have hw : C.Within D g k := ⟨t, hg, hk⟩
    obtain ⟨M, hM⟩ := target.bounded
    let u : D →ᵇ B := BoundedContinuousFunction.mkOfBound
      ⟨fun x => g x.val, continuousRealizations g hw⟩ (M + ε) (by
        intro x y
        have hx := herr x.val x.property
        have hy := herr y.val y.property
        have hab := hM x y
        rw [ht x, ht y] at hab
        have hxy := dist_triangle4 (g x.val) (f x.val) (f y.val) (g y.val)
        rw [dist_comm (f y.val) (g y.val)] at hxy
        exact hxy.trans ((add_le_add (add_le_add hx hab) hy).trans_eq (by ring)))
    refine ⟨u, ⟨g, hw, rfl⟩, ?_⟩
    rw [dist_comm]
    exact ((BoundedContinuousFunction.dist_le (by positivity : 0 ≤ ε / 2)).mpr
      (fun x => by rw [ht]; exact herr x.val x.property)).trans_lt (by linarith)
  · intro h ε he
    obtain ⟨u, ⟨g, ⟨t, hg, hk⟩, hu⟩, hdist⟩ := h ε he
    rw [dist_comm] at hdist
    refine ⟨t, ⟨g, hg, fun x hx => ?_⟩, hk⟩
    have hp := (BoundedContinuousFunction.dist_le he.le).mp hdist.le ⟨x, hx⟩
    rw [ht, congrFun hu ⟨x, hx⟩] at hp
    exact hp

end Incidence.WitnessClass
