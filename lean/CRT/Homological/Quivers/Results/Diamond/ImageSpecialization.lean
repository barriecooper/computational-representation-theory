module

public import CRT.Homological.Quivers.Results.Diamond.BaseChange
public import Mathlib.Data.Matrix.Basis

@[expose] public section

namespace Incidence.DiamondRepresentation

open Matrix

def terminalArrow {S : Type*} [Semiring S] : QuotientCoordinates S := (0, ![0, 0, 0, 1], 0)

def terminalUnit {S : Type*} [Semiring S] : MatrixFour S := Matrix.single 3 2 1

theorem polynomial_action_kernel (u : PathCoordinatesOver ParameterRing) :
    action (weights (Polynomial.X : ParameterRing)) u = 0 ↔
      ∃ c : ParameterRing, u = c • (0, 0, ![Polynomial.X, 1]) := by
  have hnorm :
      action (weights (Polynomial.X : ParameterRing)) u =
        (comparison Polynomial.X (familyLinear Polynomial.X (normalize Polynomial.X u))).val :=
    (congrArg Prod.fst (pair_normalize Polynomial.X u)).symm
  have hs (v : imageAlgebra (Polynomial.X : ParameterRing)) : v.val = 0 ↔ v = 0 :=
    ⟨fun h => Subtype.ext (show v.val = (0 : imageAlgebra Polynomial.X).val from h),
      fun h => congrArg Subtype.val h⟩
  rw [hnorm, hs, comparison_coords_zero_iff]
  constructor
  · rintro ⟨hd, h0, h1, h2, h3, hp⟩
    change u.1 = 0 at hd
    change u.2.1 0 = 0 at h0
    change u.2.1 1 = 0 at h1
    change u.2.1 2 = 0 at h2
    change Polynomial.X * u.2.1 3 = 0 at h3
    change u.2.2 0 - Polynomial.X * u.2.2 1 = 0 at hp
    refine ⟨u.2.2 1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · simpa using hd
    · funext i
      fin_cases i
      · simpa using h0
      · simpa using h1
      · simpa using h2
      · simpa using (mul_eq_zero.mp h3).resolve_left parameter_ne_zero
    · funext i
      fin_cases i
      · simpa [mul_comm] using sub_eq_zero.mp hp
      · simp
  · rintro ⟨c, rfl⟩
    simp [normalize, mul_comm]

theorem fixed_polynomial_action_kernel (z : fixedPathAlgebra ParameterRing) :
    fixedPathAction Polynomial.X z = 0 ↔
      ∃ c : ParameterRing, z = c • fixedCoordinates (0, 0, ![Polynomial.X, 1]) := by
  obtain ⟨u, rfl⟩ := fixedCoordinates.surjective z
  rw [fixedPathAction_coordinates, polynomial_action_kernel]
  exact exists_congr fun c => by rw [← map_smul, fixedCoordinates.injective.eq_iff]

/-- The polynomial nine-coordinate algebra is the actual quotient by
the kernel of the fixed path-algebra action. -/
noncomputable def polynomialQuotientEquiv :
    (fixedPathAlgebra ParameterRing ⧸
      RingHom.ker (fixedPathAction (Polynomial.X : ParameterRing)).toRingHom) ≃ₐ[ParameterRing]
      familyQuotient (Polynomial.X : ParameterRing) := by
  let F := fixedPathAction (Polynomial.X : ParameterRing)
  let g : F.range ≃ₐ[ParameterRing] imageAlgebra (Polynomial.X : ParameterRing) :=
    Subalgebra.equivOfEq _ _ (fixedImageRange (Polynomial.X : ParameterRing))
  exact (Ideal.quotientKerEquivRange F).trans (g.trans (comparisonEquiv parameter_ne_zero).symm)

/-- Evaluation on the actual polynomial image in the ambient matrix algebra. -/
noncomputable def evaluateImage (a : ℂ) :
    imageAlgebra (Polynomial.X : ParameterRing) →+* imageAlgebra a :=
  ((Polynomial.evalRingHom a).mapMatrix.comp (imageAlgebra (Polynomial.X : ParameterRing)).subtype).codRestrict (imageAlgebra a).toSubsemiring (fun z => by
      obtain ⟨u, hu⟩ := z.property
      refine ⟨mapPaths (Polynomial.evalRingHom a) u, ?_⟩
      have h := congrArg Prod.fst (map_pair (Polynomial.evalRingHom a) Polynomial.X u)
      change (Polynomial.evalRingHom a).mapMatrix (action (weights Polynomial.X) u) =
        action (weights ((Polynomial.evalRingHom a) Polynomial.X)) (mapPaths (Polynomial.evalRingHom a) u) at h
      rw [show (Polynomial.evalRingHom a) Polynomial.X = a from Polynomial.eval_X] at h
      exact h.symm.trans (congrArg (Polynomial.evalRingHom a).mapMatrix hu))

theorem specialization_square (a : ℂ) (z : familyQuotient (Polynomial.X : ParameterRing)) :
    evaluateImage a (comparison Polynomial.X z) = comparison a (specialize a z) :=
  rfl

theorem evaluateImage_surjective (a : ℂ) : Function.Surjective (evaluateImage a) := by
  intro m
  obtain ⟨z, rfl⟩ := comparison_surjective a m
  obtain ⟨u, rfl⟩ := specialize_surjective a z
  exact ⟨comparison Polynomial.X u, specialization_square a u⟩

theorem comparison_at_zero_kernel (z : familyQuotient (0 : ℂ)) :
    comparison 0 z = 0 ↔ ∃ c : ℂ, z = c • familyLinear 0 terminalArrow := by
  obtain ⟨u, rfl⟩ := familyLinear_surjective 0 z
  rw [comparison_zero_kernel]
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨e, ?_⟩
    rw [← map_smul]
    congr 1
    unfold terminalArrow
    refine Prod.ext (by simp) (Prod.ext (funext fun i => ?_) (by simp))
    fin_cases i <;> simp
  · rintro ⟨c, h⟩
    rw [← map_smul] at h
    refine ⟨c, (familyLinear_injective 0 h).trans ?_⟩
    unfold terminalArrow
    refine Prod.ext (by simp) (Prod.ext (funext fun i => ?_) (by simp))
    fin_cases i <;> simp

theorem polynomial_terminal_multiple (f : ParameterRing) :
    f • terminalUnit ∈ imageAlgebra (Polynomial.X : ParameterRing) ↔ Polynomial.X ∣ f := by
  constructor
  · rintro ⟨u, h⟩
    have he := congrFun (congrFun h 3) 2
    have he' : -Polynomial.X * u.2.1 3 = f := by
      simpa [actionLinear, action, weights, terminalUnit] using he
    exact ⟨-u.2.1 3, by rw [mul_neg, ← neg_mul, he']⟩
  · rintro ⟨g, rfl⟩
    refine ⟨(0, ![0, 0, 0, -g], 0), ?_⟩
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [actionLinear, weights, action, terminalUnit, Matrix.single]

/-- The terminal matrix unit gives a nonzero ambient cokernel class killed
by the parameter. Its scalar annihilator is exactly the principal ideal (X). -/
theorem terminal_torsion (f : ParameterRing) :
    (imageAlgebra (Polynomial.X : ParameterRing)).toSubmodule.mkQ (f • terminalUnit) = 0 ↔
      Polynomial.X ∣ f := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact polynomial_terminal_multiple f

theorem terminal_class_ne_zero :
    (imageAlgebra (Polynomial.X : ParameterRing)).toSubmodule.mkQ terminalUnit ≠ 0 := by
  intro h
  have hd := (terminal_torsion 1).mp (by simpa using h)
  have h' : Polynomial.X - Polynomial.C (0 : ℂ) ∣ (1 : ParameterRing) := by simpa using hd
  have hz := Polynomial.dvd_iff_isRoot.mp h'
  simp [Polynomial.IsRoot] at hz

end Incidence.DiamondRepresentation
