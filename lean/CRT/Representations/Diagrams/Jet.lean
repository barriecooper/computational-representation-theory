module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.DualNumber

/-!
# Moving a state through a family of tests

With the special value fixed in the kernel, the possible corrections
form either an empty set or a translate of that kernel. We test the
obstruction for all pairings together, allowing their other inputs to move.
-/

@[expose] public section
noncomputable section
namespace Incidence.Diagrams.Jet

variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- For the test `A + t D` on `z + t u`, both coefficients vanish modulo the square of t. -/
def Invisible (A D : V →ₗ[k] W) (z u : V) : Prop :=
  A z = 0 ∧ A u + D z = 0

/-- The first variation of the tests, modulo changes attainable by moving the input. -/
def obstruction (A D : V →ₗ[k] W) : LinearMap.ker A →ₗ[k] W ⧸ LinearMap.range A :=
  (LinearMap.range A).mkQ.comp (D.comp (LinearMap.ker A).subtype)

/-- Existence of a moving lift is exactly vanishing of the obstruction class. -/
theorem lift_iff (A D : V →ₗ[k] W) (z : LinearMap.ker A) :
    (∃ u, Invisible A D z u) ↔ obstruction A D z = 0 := by
  change _ ↔ Submodule.Quotient.mk (D z) = (0 : W ⧸ LinearMap.range A)
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  constructor
  · rintro ⟨u, _, h⟩
    exact ⟨-u, by rw [map_neg, eq_neg_of_add_eq_zero_left h, neg_neg]⟩
  · rintro ⟨u, h⟩
    exact ⟨-u, z.property, by rw [map_neg, h, neg_add_cancel]⟩

/-- Once a lift exists, all other corrections differ from it by the special kernel. -/
theorem freedom {A D : V →ₗ[k] W} {z u : V} (h : Invisible A D z u) (v : V) :
    Invisible A D z v ↔ v - u ∈ LinearMap.ker A := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact ⟨fun g => add_right_cancel (g.2.trans h.2.symm), fun e => ⟨h.1, by rw [e, h.2]⟩⟩

/-- Source and target coordinate changes with invertible special parts `e` and `f`.
The two equations compare the constant and linear terms of the intertwining square.
The source derivative `P` shifts the correction while the target derivative `Q`
acts on zero. -/
theorem transport {V' W' : Type} [AddCommGroup V'] [Module k V']
    [AddCommGroup W'] [Module k W'] {A D : V →ₗ[k] W} {A' D' : V' →ₗ[k] W'}
    (e : V ≃ₗ[k] V') (f : W ≃ₗ[k] W') (P : V →ₗ[k] V') (Q : W →ₗ[k] W')
    (base : ∀ x, A' (e x) = f (A x))
    (jet : ∀ x, A' (P x) + D' (e x) = f (D x) + Q (A x)) (z u : V) :
    Invisible A' D' (e z) (e u + P z) ↔ Invisible A D z u := by
  unfold Invisible
  rw [base, map_add, base, add_assoc, jet, map_eq_zero_iff _ f.injective]
  apply and_congr_right
  intro h
  rw [h, map_zero, add_zero, ← map_add, map_eq_zero_iff _ f.injective]

/-- A fixed nonzero derivative can be removable. The test is `x + t y` at the second pin. -/
theorem removable (k : Type) [Field k] :
    LinearMap.snd k k k (0, 1) ≠ 0 ∧
    Invisible (LinearMap.fst k k k) (LinearMap.snd k k k) (0, 1) (-1, 0) := by
  exact ⟨one_ne_zero, rfl, neg_add_cancel _⟩

variable {I : Type}

/-- All pairings as a single linear map to a family of dual spaces. -/
def combined (B : I → V →ₗ[k] V →ₗ[k] k) : V →ₗ[k] I → V →ₗ[k] k :=
  LinearMap.pi B

/-- Coefficients of `(B + t C) (z + t u) (w + t v)` modulo the square of t. -/
def pairing (B C : I → V →ₗ[k] V →ₗ[k] k) (i : I) (z u w v : V) : DualNumber k :=
  TrivSqZeroExt.inl (B i z w) +
    TrivSqZeroExt.inr (B i u w + C i z w + B i z v)

/-- A shared correction must work for all labels. Moving the other input cannot
reveal anything extra once the special state lies in the common radical. -/
theorem paired (B C : I → V →ₗ[k] V →ₗ[k] k) (z u : V) :
    Invisible (combined B) (combined C) z u ↔ ∀ i w v, pairing B C i z u w v = 0 := by
  constructor
  · rintro ⟨h, g⟩ i w v
    have h' (y : V) : B i z y = 0 := LinearMap.congr_fun (congrFun h i) y
    have g' : B i u w + C i z w = 0 := LinearMap.congr_fun (congrFun g i) w
    simp [pairing, h', g']
  · intro h
    constructor
    · ext i w
      simpa [pairing, combined] using congrArg TrivSqZeroExt.fst (h i w 0)
    · ext i w
      simpa [pairing, combined] using congrArg TrivSqZeroExt.snd (h i w 0)

end Incidence.Diagrams.Jet
