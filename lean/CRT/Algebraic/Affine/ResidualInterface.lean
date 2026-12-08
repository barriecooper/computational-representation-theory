module

public import CRT.Algebraic.Affine.Jacobian
public import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.Abel

@[expose] public section

namespace Incidence.AffineGraph

open MvPolynomial

/-- Evaluate a first-order perturbation of both the vertices and the edge data
at a chosen consistent base. -/
theorem Graph.eval_dual_residual (G : Graph V E) {b : C1 E} (x : G.Solution b)
    (u : C0 V) (β : C1 E) (e : E) :
    eval (fun v => (⟨x.val v, u v⟩ : DualNumber F₂))
      (G.residual (fun e => (⟨b e, β e⟩ : DualNumber F₂)) e) =
      (⟨0, G.delta u e - β e⟩ : DualNumber F₂) := by
  rw [G.eval_residual]
  apply TrivSqZeroExt.ext
  · change x.val (G.target e) - x.val (G.source e) - b e = 0
    exact sub_eq_zero.mpr (congrFun x.property e)
  · rfl

abbrev Graph.FirstOrderLift (G : Graph V E) {b : C1 E} (x : G.Solution b) (β : C1 E) :=
  {u : C0 V // ∀ e, eval (fun v => (⟨x.val v, u v⟩ : DualNumber F₂))
    (G.residual (fun e => (⟨b e, β e⟩ : DualNumber F₂)) e) = 0}

def Graph.firstOrderLiftEquiv (G : Graph V E) {b : C1 E} (x : G.Solution b) (β : C1 E) :
    G.FirstOrderLift x β ≃ G.Solution β where
  toFun u := ⟨u.val, funext fun e => by
    have h := u.property e
    rw [G.eval_dual_residual] at h
    exact sub_eq_zero.mp (congrArg TrivSqZeroExt.snd h)⟩
  invFun u := ⟨u.val, fun e => by
    rw [G.eval_dual_residual, u.property]
    apply TrivSqZeroExt.ext
    · rfl
    · exact sub_self _⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem Graph.firstOrderLift_iff (G : Graph V E) {b : C1 E} (x : G.Solution b) (β : C1 E) :
    Nonempty (G.FirstOrderLift x β) ↔ G.classOf β = 0 := by
  rw [G.class_eq_zero_iff]
  exact ⟨fun ⟨u⟩ => ⟨G.firstOrderLiftEquiv x β u⟩,
    fun ⟨u⟩ => ⟨(G.firstOrderLiftEquiv x β).symm u⟩⟩

def Graph.firstOrderFreedom (G : Graph V E) {b : C1 E} (x : G.Solution b)
    {β : C1 E} (u : G.FirstOrderLift x β) :
    G.FirstOrderLift x β ≃ LinearMap.ker G.delta :=
  (G.firstOrderLiftEquiv x β).trans (G.solutionEquivKernel (G.firstOrderLiftEquiv x β u))

section
variable (G : Graph (I ⊕ L) EL) (H : Graph (I ⊕ R) ER)

theorem glued_polynomial_defect {b : C1 EL} {c : C1 ER}
    (x : G.Solution b) (y : H.Solution c) :
    (fun e => eval (glueVertices x.val y.val) ((join G H).residual (Sum.elim b c) e)) =
      insertRight (H.delta (extendRight (mismatch x.val y.val))) := by
  rw [(join G H).residual_vector]
  funext e
  cases e with
  | inl e =>
    have h := congrFun (delta_join_left G H (glueVertices x.val y.val)) e
    rw [glueVertices_left, x.property] at h
    change ((join G H).delta (glueVertices x.val y.val) (.inl e)) - b e = 0
    exact sub_eq_zero.mpr h
  | inr e =>
    have h := congrFun (delta_join_right G H (glueVertices x.val y.val)) e
    rw [glueVertices_right_defect, map_add, y.property] at h
    change (join G H).delta (glueVertices x.val y.val) (.inr e) - c e =
      H.delta (extendRight (mismatch x.val y.val)) e
    rw [show (join G H).delta (glueVertices x.val y.val) (.inr e) =
      c e + H.delta (extendRight (mismatch x.val y.val)) e from h]
    abel

theorem glued_defect_class [Fintype I] [Fintype L] [Fintype R]
    [DecidableEq I] [DecidableEq L] [DecidableEq R] {b : C1 EL} {c : C1 ER}
    (x : G.Solution b) (y : H.Solution c) :
    (join G H).jacobianCokernelEquiv (Sum.elim b c) (glueVertices x.val y.val)
      (Submodule.Quotient.mk (fun e =>
        eval (glueVertices x.val y.val) ((join G H).residual (Sum.elim b c) e))) =
      -connection G H (obstruction G H x y) := by
  rw [(join G H).jacobian_residual_class, connection_obstruction]

theorem glued_residual_global_class [Finite I] [Finite L] [Finite R] [Finite EL] [Finite ER]
    {b : C1 EL} {c : C1 ER} (x : G.Solution b) (y : H.Solution c) :
    (join G H).classOf (fun e =>
      eval (glueVertices x.val y.val) ((join G H).residual (Sum.elim b c) e)) = 0 ↔
      Nonempty (Pushout.Compatible (leftLeg G b) (rightLeg H c) model) := by
  rw [(join G H).residual_class, neg_eq_zero, ← obstruction_zero_iff_global G H x y,
    obstruction_zero_iff_incidence]

#print axioms Graph.firstOrderLift_iff
#print axioms glued_polynomial_defect
#print axioms glued_defect_class
#print axioms glued_residual_global_class

end
end Incidence.AffineGraph
