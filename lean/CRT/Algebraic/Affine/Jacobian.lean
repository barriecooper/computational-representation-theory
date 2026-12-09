module

public import CRT.Algebraic.Affine.Comparison
public import CRT.Algebraic.Affine.Incidence
public import CRT.Transformations.Specialization
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace Incidence.AffineGraph

open MvPolynomial Matrix

/-- The polynomial row preserves the prescribed orientation and edge occurrence. -/
noncomputable def Graph.residual {K : Type*} [CommRing K] (G : Graph V E) (b : E → K)
    (e : E) : MvPolynomial V K :=
  X (G.target e) - X (G.source e) - C (b e)

@[simp] theorem Graph.eval_residual {K : Type*} [CommRing K] (G : Graph V E)
    (b : E → K) (x : V → K) (e : E) :
    eval x (G.residual b e) = x (G.target e) - x (G.source e) - b e := by
  simp [Graph.residual]

theorem Graph.jacobian_entry {K : Type*} [CommRing K] [DecidableEq V]
    (G : Graph V E) (b : E → K) (x : V → K) (e : E) (v : V) :
    Specialization.evaluatedJacobian id (G.residual b) x e v =
      (if G.target e = v then 1 else 0) - (if G.source e = v then 1 else 0) := by
  simp [Specialization.evaluatedJacobian, Graph.residual, pderiv_X, Pi.single_apply]

theorem Graph.jacobian_mulVec {K : Type*} [CommRing K] [Fintype V] [DecidableEq V]
    (G : Graph V E) (b : E → K) (x u : V → K) (e : E) :
    (Specialization.evaluatedJacobian id (G.residual b) x *ᵥ u) e =
      u (G.target e) - u (G.source e) := by
  simp only [Matrix.mulVec, dotProduct, G.jacobian_entry, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem Graph.jacobian_action [Fintype V] [DecidableEq V] (G : Graph V E)
    (b : C1 E) (x : C0 V) :
    (Specialization.evaluatedJacobian id (G.residual b) x).mulVecLin = G.delta := by
  exact LinearMap.ext fun u => funext (G.jacobian_mulVec b x u)

theorem Graph.residual_vector (G : Graph V E) (b : C1 E) (x : C0 V) :
    (fun e => eval x (G.residual b e)) = G.delta x - b := by
  funext e
  exact G.eval_residual b x e

def Graph.zeroLocusEquivAssignment [Finite V] [Finite E] (G : Graph V E) (b : C1 E) :
    {x : C0 V // ∀ e, eval x (G.residual b e) = 0} ≃
      Assignment (G.presentation b) model :=
  (show {x : C0 V // ∀ e, eval x (G.residual b e) = 0} ≃ G.Solution b from
    { toFun := fun x => ⟨x.val, funext fun e => sub_eq_zero.mp
        ((G.eval_residual b x.val e).symm.trans (x.property e))⟩
      invFun := fun x => ⟨x.val, fun e => (G.eval_residual b x.val e).trans
        (sub_eq_zero.mpr (congrFun x.property e))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans (G.solutionEquivAssignment b)

/-- With identity columns, the two linear maps are equal, so kernels and cokernels
have the same representatives. This comparison works at every valuation. -/
noncomputable def Graph.jacobianKernelEquiv [Fintype V] [DecidableEq V] (G : Graph V E)
    (b : C1 E) (x : C0 V) :
    LinearMap.ker (Specialization.evaluatedJacobian id (G.residual b) x).mulVecLin ≃ₗ[F₂]
      LinearMap.ker G.delta :=
  LinearEquiv.ofEq _ _ (congrArg LinearMap.ker (G.jacobian_action b x))

noncomputable def Graph.jacobianCokernelEquiv [Fintype V] [DecidableEq V] (G : Graph V E)
    (b : C1 E) (x : C0 V) :
    (C1 E ⧸ LinearMap.range (Specialization.evaluatedJacobian id (G.residual b) x).mulVecLin) ≃ₗ[F₂]
      G.H1 :=
  Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range (G.jacobian_action b x))

@[simp] theorem Graph.jacobianCokernelEquiv_mk [Fintype V] [DecidableEq V] (G : Graph V E)
    (b : C1 E) (x : C0 V) (c : C1 E) :
    G.jacobianCokernelEquiv b x (Submodule.Quotient.mk c) = G.classOf c :=
  Submodule.quotEquivOfEq_mk _ _ _ _

theorem Graph.residual_class (G : Graph V E) (b : C1 E) (x : C0 V) :
    G.classOf (fun e => eval x (G.residual b e)) = -G.classOf b := by
  rw [G.residual_vector, map_sub, (G.class_eq_zero_iff _).mpr ⟨⟨x, rfl⟩⟩, zero_sub]

theorem Graph.jacobian_residual_class [Fintype V] [DecidableEq V] (G : Graph V E)
    (b : C1 E) (x : C0 V) :
    G.jacobianCokernelEquiv b x (Submodule.Quotient.mk (fun e => eval x (G.residual b e))) =
      -G.classOf b := by
  rw [G.jacobianCokernelEquiv_mk, G.residual_class]

#print axioms Graph.jacobian_action
#print axioms Graph.zeroLocusEquivAssignment
#print axioms Graph.jacobian_residual_class

end Incidence.AffineGraph
