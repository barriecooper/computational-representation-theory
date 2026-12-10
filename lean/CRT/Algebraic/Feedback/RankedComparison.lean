module

public import CRT.Algebraic.Feedback.Affine
public import CRT.Algebraic.Deformation.Quivers.Transfer

@[expose] public section

namespace Incidence.AffineFeedback

/-- Removing the rank guard gives the same path weights on strictly lower
triangular propagation. -/
theorem pathWeight_eq_ranked {R : Type*} [Semiring R] {n : Nat}
    (A : Matrix (Fin n) (Fin n) R) (ranked : ∀ i j, i ≤ j → A i j = 0)
    (k : Nat) (i j : Fin n) :
    pathWeight A k i j = ProductWitnessQuiver.pathWeight A k i j :=
  (pathWeight_eq_pow A k i j).trans
    (ProductWitnessQuiver.pathWeight_eq_pow A ranked k i j).symm

end Incidence.AffineFeedback
