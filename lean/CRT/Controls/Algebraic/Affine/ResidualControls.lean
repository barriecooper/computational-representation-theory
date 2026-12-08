module

public import CRT.Algebraic.Affine.ResidualInterface
public import CRT.Controls.Algebraic.Affine.Controls
meta import CRT.Controls.Algebraic.Affine.Controls
meta import CRT.Algebraic.Affine.Interface
meta import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Incidence.AffineGraph

/-- Evaluate only the listed rows, with two endpoint reads, one label read and
two subtractions per row. The caller supplies the edge order. -/
def Graph.sparseResiduals {K : Type*} [CommRing K] (G : Graph V E)
    (b : E → K) (x : V → K) (order : Fin n → E) : Array K :=
  Array.ofFn fun i =>
    let e := order i
    x (G.target e) - x (G.source e) - b e

@[simp] theorem Graph.sparseResiduals_size {K : Type*} [CommRing K] (G : Graph V E)
    (b : E → K) (x : V → K) (order : Fin n → E) :
    (G.sparseResiduals b x order).size = n := by
  simp [Graph.sparseResiduals]

theorem Graph.sparseResiduals_get {K : Type*} [CommRing K] (G : Graph V E)
    (b : E → K) (x : V → K) (order : Fin n → E) (i : Fin n) :
    (G.sparseResiduals b x order)[i.val]'(by simp) = MvPolynomial.eval x (G.residual b (order i)) := by
  simp [Graph.sparseResiduals]

namespace Controls

def parallelDefect (leftLabel rightLabel : F₂) : Array F₂ :=
  let b : Unit → F₂ := fun _ => leftLabel
  let c : Unit → F₂ := fun _ => rightLabel
  (join edge edge).sparseResiduals (Sum.elim b c)
    (glueVertices (edgeSolution leftLabel 0).val (edgeSolution rightLabel 0).val)
    (fun i : Fin 2 => if i.val = 0 then .inl () else .inr ())

def pathDefect (b c : C1 Bool) (s t : F₂) : Array F₂ :=
  (join path path).sparseResiduals (Sum.elim b c)
    (glueVertices (pathSolution b s).val (pathSolution c t).val)
    (fun i : Fin 4 => if i.val < 2 then .inl (i.val = 1) else .inr (i.val = 3))

def polynomialControls : List (Array F₂) :=
  [parallelDefect 0 1, parallelDefect 0 0,
    pathDefect (fun _ => 0) (fun e => if e then 1 else 0) 0 0,
    pathDefect (fun _ => 0) (fun _ => 1) 0 0,
    pathDefect (fun _ => 0) (fun _ => 0) 1 0]

#guard polynomialControls == [#[0, 1], #[0, 0], #[0, 0, 0, 1], #[0, 0, 0, 0], #[0, 0, 1, 1]]
#eval polynomialControls.map (Array.map ZMod.val)

/-- The last control has a nonzero residual vector but its class vanishes. -/
theorem adjustable_path_residual_class :
    (join path path).classOf (fun e =>
      MvPolynomial.eval (glueVertices (pathSolution 0 1).val (pathSolution 0 0).val)
        ((join path path).residual (Sum.elim 0 0) e)) = 0 := by
  rw [(join path path).residual_class]
  have h : (Sum.elim 0 0 : Bool ⊕ Bool → F₂) = 0 := by
    funext e
    cases e <;> rfl
  rw [h, map_zero, neg_zero]

theorem parallel_dual_error :
    ¬ Nonempty ((join edge edge).FirstOrderLift (b := 0) ⟨0, map_zero _⟩
      (Sum.elim (fun _ => 0) (fun _ => 1))) := by
  rw [(join edge edge).firstOrderLift_iff, (join edge edge).class_eq_zero_iff]
  rintro ⟨z⟩
  have h := parallelParity_delta z.val
  rw [z.property] at h
  exact (show (0 : F₂) - 1 ≠ 0 by decide) h

theorem parallel_dual_correction :
    Nonempty ((join edge edge).FirstOrderLift (b := 0) ⟨0, map_zero _⟩
      (Sum.elim (fun _ => 1) (fun _ => 1))) := by
  let x := edgeSolution 1 0
  let z := (joinSolutionEquiv edge edge _ _).symm ⟨(x, x), funext fun _ => sub_self _⟩
  exact ⟨((join edge edge).firstOrderLiftEquiv ⟨0, map_zero _⟩ _).symm z⟩

#print axioms Graph.sparseResiduals_get
#print axioms adjustable_path_residual_class
#print axioms parallel_dual_error

end Controls
end Incidence.AffineGraph
