module

public import CRT.Homological.Quivers.Results.Diamond.FamilyAlgebra
import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

namespace Incidence.DiamondRepresentation

open Matrix
open ProductWitnessQuiver ProductWitnessTangent MELMultivariateArithmetic

abbrev ParameterRing := Polynomial ℂ

noncomputable def universalStages : StageForms 1 4 ParameterRing :=
  Fin.lastCases
    (fun i => Polynomial.C (registerForm (r := 1) (1 : Fin 3) i) -
        Polynomial.X * Polynomial.C (registerForm (r := 1) (0 : Fin 3) i),
      Polynomial.C ∘ inputForm 3 (0 : Fin 1))
    (fun j => (Polynomial.C ∘ (operands diamondSecondBranch j).1,
      Polynomial.C ∘ (operands diamondSecondBranch j).2))

theorem universalStages_specialize (a : ℂ) :
    (fun j => (Polynomial.eval a ∘ (universalStages j).1, Polynomial.eval a ∘ (universalStages j).2)) =
      operands (diamondFamily a) := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [universalStages, diamondFamily, operands, Fin.lastCases_last]
    apply Prod.ext <;> funext i
    · simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp
  · simp only [universalStages, diamondFamily, operands, Fin.lastCases_castSucc]
    apply Prod.ext <;> funext i <;> simp

def mapPaths {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T)
    (z : PathCoordinatesOver S) : PathCoordinatesOver T :=
  (φ ∘ z.1, φ ∘ z.2.1, φ ∘ z.2.2)

def mapQuotientCoordinates {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T)
    (z : QuotientCoordinates S) : QuotientCoordinates T :=
  (φ ∘ z.1, φ ∘ z.2.1, φ z.2.2)

theorem map_pair {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T)
    (a : S) (z : PathCoordinatesOver S) :
    ((φ.mapMatrix (pairLinear a z).1 : MatrixFour T), (φ.mapMatrix (pairLinear a z).2 : MatrixTwo T)) =
      pairLinear (φ a) (mapPaths φ z) := by
  apply Prod.ext
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [weights, action, mapPaths]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [rightEdgeAction, mapPaths]

/-- Base-ring maps specialize the genuine algebra in the pair of matrix rings. -/
def mapFamily {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T) (a : S)
    (b : T) (h : φ a = b) : familyQuotient a →+* familyQuotient b :=
  ((RingHom.prodMap φ.mapMatrix φ.mapMatrix).comp
    (familyQuotient a).subtype).codRestrict (familyQuotient b).toSubsemiring
    (fun z => by
      obtain ⟨u, hu⟩ := z.property
      refine ⟨mapPaths φ u, ?_⟩
      change pairLinear b (mapPaths φ u) =
        (φ.mapMatrix z.val.1, φ.mapMatrix z.val.2)
      rw [← hu, map_pair, h])

theorem mapFamily_coords {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T) (a : S)
    (b : T) (h : φ a = b) (z : QuotientCoordinates S) :
    mapFamily φ a b h (familyLinear a z) = familyLinear b (mapQuotientCoordinates φ z) := by
  apply Subtype.ext
  change (φ.mapMatrix (pairLinear a (representatives z)).1,
    φ.mapMatrix (pairLinear a (representatives z)).2) =
    pairLinear b (representatives (mapQuotientCoordinates φ z))
  rw [map_pair, h]
  congr 1
  simp only [mapPaths, mapQuotientCoordinates, representatives_apply]
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  fin_cases i <;> simp

noncomputable def specialize (a : ℂ) :
    familyQuotient (Polynomial.X : ParameterRing) →+* familyQuotient a :=
  mapFamily (Polynomial.evalRingHom a) Polynomial.X a (Polynomial.eval_X)

theorem specialize_coords (a : ℂ) (u : QuotientCoordinates ParameterRing) :
    specialize a (familyLinear Polynomial.X u) =
      familyLinear a (mapQuotientCoordinates (Polynomial.evalRingHom a) u) :=
  mapFamily_coords _ _ _ _ _

theorem specialize_surjective (a : ℂ) : Function.Surjective (specialize a) := by
  intro z
  obtain ⟨u, rfl⟩ := familyLinear_surjective a z
  refine ⟨familyLinear Polynomial.X (mapQuotientCoordinates Polynomial.C u), ?_⟩
  rw [specialize_coords]
  congr 1
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
  all_goals simp [mapQuotientCoordinates]

/-- The abstract specialized algebra is the evaluation quotient. Its
kernel consists of multiples of the scalar parameter equation. -/
theorem specialize_zero_iff (a : ℂ) (z : familyQuotient (Polynomial.X : ParameterRing)) :
    specialize a z = 0 ↔ ∃ w : familyQuotient (Polynomial.X : ParameterRing),
      z = (Polynomial.X - Polynomial.C a) • w := by
  obtain ⟨u, rfl⟩ := familyLinear_surjective Polynomial.X z
  rw [specialize_coords]
  constructor
  · intro h
    have hu := familyLinear_injective a (h.trans (map_zero (familyLinear a)).symm)
    have d (i : Fin 4) : Polynomial.X - Polynomial.C a ∣ u.1 i := by
      rw [Polynomial.dvd_iff_isRoot]
      exact congrFun (congrArg Prod.fst hu) i
    have e (i : Fin 4) : Polynomial.X - Polynomial.C a ∣ u.2.1 i := by
      rw [Polynomial.dvd_iff_isRoot]
      exact congrFun (congrArg (fun v : QuotientCoordinates ℂ => v.2.1) hu) i
    have p : Polynomial.X - Polynomial.C a ∣ u.2.2 := by
      rw [Polynomial.dvd_iff_isRoot]
      exact congrArg (fun v : QuotientCoordinates ℂ => v.2.2) hu
    choose d' hd using d
    choose e' he using e
    obtain ⟨p', hp⟩ := p
    refine ⟨familyLinear Polynomial.X (d', e', p'), ?_⟩
    rw [← map_smul]
    congr 1
    exact Prod.ext (funext hd) (Prod.ext (funext he) hp)
  · rintro ⟨w, h⟩
    obtain ⟨v, rfl⟩ := familyLinear_surjective Polynomial.X w
    rw [← map_smul] at h
    rw [familyLinear_injective _ h]
    have hz : (Polynomial.evalRingHom a) (Polynomial.X - Polynomial.C a) = 0 := by simp
    have hmap : mapQuotientCoordinates (Polynomial.evalRingHom a)
        ((Polynomial.X - Polynomial.C a) • v) = 0 := by
      refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
      all_goals simp only [mapQuotientCoordinates, Prod.smul_fst, Prod.smul_snd, Function.comp_apply,
        Pi.smul_apply, smul_eq_mul, map_mul, hz, zero_mul]
      all_goals rfl
    rw [hmap, map_zero]

/-- The evaluation fiber as an actual ring quotient. The ideal in the
denominator is identified with the scalar multiples by `specialize_zero_iff`. -/
noncomputable def evaluationQuotientEquiv (a : ℂ) :
    (familyQuotient (Polynomial.X : ParameterRing) ⧸ RingHom.ker (specialize a)) ≃+*
      familyQuotient a :=
  RingHom.quotientKerEquivOfSurjective (specialize_surjective a)

noncomputable def familyBasis (S : Type*) [CommRing S] (a : S) :
    Module.Basis (Fin 4 ⊕ (Fin 4 ⊕ Unit)) S (familyQuotient a) :=
  ((Pi.basisFun S (Fin 4)).prod
    ((Pi.basisFun S (Fin 4)).prod (Module.Basis.singleton Unit S))).map (familyBasisCoordinates a)

theorem family_finrank {S : Type*} [CommRing S] [Nontrivial S] (a : S) :
    Module.finrank S (familyQuotient a) = 9 := by
  rw [Module.finrank_eq_card_basis (familyBasis S a)]
  decide

theorem parameter_ne_zero : (Polynomial.X : ParameterRing) ≠ 0 := Polynomial.X_ne_zero

/-- The polynomial image has the same free rank-nine coordinates as the
quotient. At zero this continues to hold for the evaluation quotient,
while its comparison to the numerical image loses one coordinate. -/
noncomputable def polynomialImageBasis :
    Module.Basis (Fin 4 ⊕ (Fin 4 ⊕ Unit)) ParameterRing (imageAlgebra (Polynomial.X : ParameterRing)) :=
  (familyBasis ParameterRing Polynomial.X).map (comparisonEquiv parameter_ne_zero).toLinearEquiv

theorem polynomial_image_finrank : Module.finrank ParameterRing
    (imageAlgebra (Polynomial.X : ParameterRing)) = 9 := by
  rw [Module.finrank_eq_card_basis polynomialImageBasis]
  decide

theorem comparison_zero_kernel (u : QuotientCoordinates ℂ) :
    comparison 0 (familyLinear 0 u) = 0 ↔
      ∃ e : ℂ, u = (0, ![0, 0, 0, e], 0) := by
  rw [comparison_coords_zero_iff]
  constructor
  · rintro ⟨hd, h0, h1, h2, _, hp⟩
    refine ⟨u.2.1 3, Prod.ext hd (Prod.ext (funext fun i => ?_) hp)⟩
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · rfl
  · rintro ⟨e, rfl⟩
    simp

end Incidence.DiamondRepresentation
