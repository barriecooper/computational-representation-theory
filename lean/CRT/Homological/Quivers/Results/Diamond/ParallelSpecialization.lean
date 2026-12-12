module

public import CRT.Homological.Quivers.Results.Diamond.MetricSpecialization
public import Mathlib.Algebra.Algebra.Prod

@[expose] public section

namespace Incidence.DiamondRepresentation

noncomputable section

/-- Independent paths on two components of a disjoint union act on their
own blocks. Both components can be specialized along the same parameter. -/
def parallelAction {S : Type*} [CommRing S] (a b : S) :
    (fixedPathAlgebra S × fixedPathAlgebra S) →ₐ[S] (MatrixFour S × MatrixFour S) :=
  (fixedPathAction a).prodMap (fixedPathAction b)

theorem parallel_image_iff {S : Type*} [CommRing S] (a b : S) (u v : MatrixFour S) :
    (u,v) ∈ (parallelAction a b).range ↔ u ∈ imageAlgebra a ∧ v ∈ imageAlgebra b := by
  rw [← fixedImageRange a, ← fixedImageRange b]
  constructor
  · rintro ⟨⟨x,y⟩, h⟩
    exact ⟨⟨x, congrArg Prod.fst h⟩, ⟨y, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    exact ⟨(x,y), Prod.ext hx hy⟩

/-- The actual image retains independent multiplication in the two blocks. -/
def parallelImageEquiv {S : Type*} [CommRing S] (a b : S) :
    (parallelAction a b).range ≃ₐ[S] (imageAlgebra a × imageAlgebra b) where
  toFun x :=
    let hx := (parallel_image_iff a b x.val.1 x.val.2).mp x.property
    (⟨x.val.1,hx.1⟩,⟨x.val.2,hx.2⟩)
  invFun x := ⟨(x.1.val,x.2.val), (parallel_image_iff a b _ _).mpr ⟨x.1.property,x.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Coordinatewise polynomial evaluation commutes with the actual action
on each path algebra, including for the weight shifted by one. -/
theorem parallel_action_specializes (z : ℂ) (u v : PathCoordinatesOver ParameterRing) :
    Prod.map (Polynomial.evalRingHom z).mapMatrix (Polynomial.evalRingHom z).mapMatrix
      (parallelAction (Polynomial.X : ParameterRing) (Polynomial.X - 1)
        (fixedCoordinates u,fixedCoordinates v)) =
      parallelAction z (z-1)
        (fixedCoordinates (mapPaths (Polynomial.evalRingHom z) u),
         fixedCoordinates (mapPaths (Polynomial.evalRingHom z) v)) := by
  apply Prod.ext
  · change (Polynomial.evalRingHom z).mapMatrix (fixedPathAction Polynomial.X (fixedCoordinates u)) =
      fixedPathAction z (fixedCoordinates (mapPaths (Polynomial.evalRingHom z) u))
    rw [fixedPathAction_coordinates, fixedPathAction_coordinates]
    simpa using congrArg Prod.fst (map_pair (Polynomial.evalRingHom z) Polynomial.X u)
  · change (Polynomial.evalRingHom z).mapMatrix (fixedPathAction (Polynomial.X - 1) (fixedCoordinates v)) =
      fixedPathAction (z-1) (fixedCoordinates (mapPaths (Polynomial.evalRingHom z) v))
    rw [fixedPathAction_coordinates, fixedPathAction_coordinates]
    have hz : Polynomial.evalRingHom z (Polynomial.X - 1) = z-1 := by
      rw [map_sub, map_one]
      change (Polynomial.X : ParameterRing).eval z - 1 = z - 1
      rw [Polynomial.eval_X]
    rw [← hz]
    exact congrArg Prod.fst (map_pair (Polynomial.evalRingHom z) (Polynomial.X - 1) v)

theorem parallel_specialized_rank (z : ℂ) :
    Module.finrank ℂ ((parallelAction z (z-1)).range) =
      if z = 0 ∨ z = 1 then 17 else 18 := by
  rw [(parallelImageEquiv z (z-1)).toLinearEquiv.finrank_eq, Module.finrank_prod]
  by_cases h₀ : z = 0
  · subst z
    rw [zeroImage_finrank, activeImage_finrank (by norm_num : (0 : ℂ) - 1 ≠ 0)]
    simp
  by_cases h₁ : z = 1
  · subst z
    rw [sub_self, activeImage_finrank (one_ne_zero : (1 : ℂ) ≠ 0), zeroImage_finrank]
    simp
  · rw [activeImage_finrank h₀, activeImage_finrank (sub_ne_zero.mpr h₁)]
    simp [h₀, h₁]

theorem scalar_terminal_multiple {S : Type*} [CommRing S] (a f : S) :
    f • terminalUnit ∈ imageAlgebra a ↔ a ∣ f := by
  constructor
  · rintro ⟨u,h⟩
    have he := congrFun (congrFun h 3) 2
    have he' : -a * u.2.1 3 = f := by
      simpa [actionLinear, action, weights, terminalUnit] using he
    exact ⟨-u.2.1 3, by rw [mul_neg, ← neg_mul, he']⟩
  · rintro ⟨g,rfl⟩
    refine ⟨(0, ![0, 0, 0, -g], 0), ?_⟩
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [actionLinear, weights, action, terminalUnit, Matrix.single]

/-- In the true polynomial image cokernel, the two terminal directions
are annihilated by different parameter factors. -/
theorem parallel_terminal_cokernel (f g : ParameterRing) :
    (parallelAction (Polynomial.X : ParameterRing) (Polynomial.X - 1)).range.toSubmodule.mkQ
      (f • terminalUnit,g • terminalUnit) = 0 ↔
        Polynomial.X ∣ f ∧ Polynomial.X - 1 ∣ g := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change (_,_) ∈ (parallelAction (Polynomial.X : ParameterRing) (Polynomial.X - 1)).range ↔ _
  rw [parallel_image_iff, scalar_terminal_multiple, scalar_terminal_multiple]

theorem parallel_common_terminal_cokernel (f : ParameterRing) :
    (parallelAction (Polynomial.X : ParameterRing) (Polynomial.X - 1)).range.toSubmodule.mkQ
      (f • terminalUnit,f • terminalUnit) = 0 ↔
        Polynomial.X * (Polynomial.X - 1) ∣ f := by
  rw [parallel_terminal_cokernel]
  have hc : IsCoprime (Polynomial.X : ParameterRing) (Polynomial.X - 1) :=
    ⟨1,-1,by ring⟩
  exact ⟨fun h => hc.mul_dvd h.1 h.2,
    fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩⟩

theorem parallel_terminal_specialization (z : ℂ) :
    (((terminalUnit,0) : MatrixFour ℂ × MatrixFour ℂ) ∈ (parallelAction z (z-1)).range ↔ z ≠ 0) ∧
      (((0,terminalUnit) : MatrixFour ℂ × MatrixFour ℂ) ∈ (parallelAction z (z-1)).range ↔ z ≠ 1) := by
  rw [parallel_image_iff, parallel_image_iff, terminal_unit_in_image, terminal_unit_in_image]
  simp [sub_ne_zero]

end

end Incidence.DiamondRepresentation
