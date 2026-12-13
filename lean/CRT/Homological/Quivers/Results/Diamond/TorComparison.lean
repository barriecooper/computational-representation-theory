module

public import CRT.Homological.Quivers.Results.Diamond.JetTor

@[expose] public section

namespace Incidence.DiamondRepresentation.Terminal.Presentation

open CategoryTheory CategoryTheory.MonoidalCategory HomologicalComplex
noncomputable section

variable {R : Type} [CommRing R]

def cyclesComparison (K : ChainComplex (ModuleCat R) ℕ) (hz : (K.sc 1).f = 0) :
    K.homology 1 ≅ K.cycles 1 := ((K.sc 1).asIsoHomologyπ hz).symm

private theorem compare_cycles {K L : ChainComplex (ModuleCat R) ℕ}
    (φ : K ⟶ L) (hk : (K.sc 1).f = 0) (hl : (L.sc 1).f = 0) :
    homologyMap φ 1 ≫ (cyclesComparison L hl).hom =
      (cyclesComparison K hk).hom ≫ cyclesMap φ 1 := by
  rw [← cancel_epi (K.homologyπ 1),← Category.assoc,homologyπ_naturality,Category.assoc,
    ← Category.assoc (K.homologyπ 1)]
  have h (A : ChainComplex (ModuleCat R) ℕ) (ha : (A.sc 1).f = 0) :
      A.homologyπ 1 ≫ (cyclesComparison A ha).hom = 𝟙 _ :=
    ((A.sc 1).asIsoHomologyπ ha).hom_inv_id
  rw [h,h,Category.comp_id,Category.id_comp]

variable {X X' : ModuleCat R} (Y : ModuleCat R)

abbrev tensorResolution (P : ProjectiveResolution X) :=
  (((tensoringRight (ModuleCat R)).obj Y).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj P.complex

/-- For a two-term presentation the comparison lands directly in cycles. -/
def torCycles (P : ProjectiveResolution X) (hp : ((tensorResolution Y P).sc 1).f = 0) :
    ((Tor' (ModuleCat R) 1).obj X).obj Y ≅ (tensorResolution Y P).cycles 1 :=
  P.isoLeftDerivedObj ((tensoringRight (ModuleCat R)).obj Y) 1 ≪≫ cyclesComparison _ hp

/-- Natural in the presented variable for every augmentation-compatible lift.
In particular Y may be any finite jet, including the zero jet. -/
theorem torCycles_natural (u : X ⟶ X') (P : ProjectiveResolution X)
    (Q : ProjectiveResolution X') (φ : P.complex ⟶ Q.complex)
    (hu : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ u)
    (hp : ((tensorResolution Y P).sc 1).f = 0) (hq : ((tensorResolution Y Q).sc 1).f = 0) :
    ((Tor' (ModuleCat R) 1).map u).app Y ≫ (torCycles Y Q hq).hom =
      (torCycles Y P hp).hom ≫ cyclesMap
        ((((tensoringRight (ModuleCat R)).obj Y).mapHomologicalComplex _).map φ) 1 := by
  let F := (tensoringRight (ModuleCat R)).obj Y
  let ψ := (F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ
  change (F.leftDerived 1).map u ≫ (Q.isoLeftDerivedObj F 1).hom ≫
    (cyclesComparison _ hq).hom = ((P.isoLeftDerivedObj F 1).hom ≫
    (cyclesComparison _ hp).hom) ≫ cyclesMap ψ 1
  rw [← Category.assoc,ProjectiveResolution.isoLeftDerivedObj_hom_naturality u P Q φ hu,
    Category.assoc,Category.assoc,Functor.comp_map,homologyFunctor_map,compare_cycles]

theorem resolution_no_boundaries {M P N : Type} [AddCommGroup M] [AddCommGroup P]
    [AddCommGroup N] [Module R M] [Module R P] [Module R N]
    [Module.Projective R M] [Module.Projective R P]
    (f : M →ₗ[R] P) (g : P →ₗ[R] N) (hf : Function.Injective f)
    (he : f.range = g.ker) (hg : Function.Surjective g) :
    ((tensorResolution Y (resolution f g hf he hg)).sc 1).f = 0 := by
  let F := (tensoringRight (ModuleCat R)).obj Y
  change F.map ((complex f).d ((ComplexShape.down ℕ).prev 1) 1) = 0
  rw [show (ComplexShape.down ℕ).prev 1 = 2 by simp]
  change F.map ((complex f).d (1+1) 1) = 0
  rw [complex_d,show differential f 1 = 0 from rfl]
  exact F.map_zero _ _

end
end Incidence.DiamondRepresentation.Terminal.Presentation
