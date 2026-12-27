module

public import CRT.Algebraic.Observation.FixedRisk

/-!
# A contrasting noise model
Repeated measurements are useless in the worst case when each occurrence
can independently receive an error from the same allowed set.
-/

@[expose] public section
namespace Incidence.Recovery
variable {I X Y J : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- Independent coordinate bounds, with no total energy constraint. -/
def Box (D : X → I → Y) (δ ε : ℝ) :=
  ∃ F : (I → Y) → X, ∀ x y, (∀ i, ‖y i - D x i‖ ≤ δ) → ‖F y - x‖ ≤ ε

/-- Ignore extra data in one direction. In the other, the adversary
may repeat the same error vector at every copy. -/
theorem repeatBox (D : X → I → Y) (δ ε : ℝ) (j : J) :
    Box (fun (x : X) (p : I × J) => D x p.1) δ ε ↔ Box D δ ε := by
  constructor
  · rintro ⟨F,h⟩
    exact ⟨fun y => F (fun p => y p.1),fun x y a => h x _ (fun p => a p.1)⟩
  rintro ⟨F,h⟩
  exact ⟨fun y => F (fun i => y (i,j)),fun x y a => h x _ (fun i => a (i,j))⟩

end Incidence.Recovery
