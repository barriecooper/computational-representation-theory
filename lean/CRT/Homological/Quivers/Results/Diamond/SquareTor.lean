module

public import CRT.Homological.Quivers.Results.Diamond.PrincipalCycles

@[expose] public section

namespace Incidence.DiamondRepresentation.Terminal.Presentation

open CategoryTheory CategoryTheory.MonoidalCategory HomologicalComplex
noncomputable section

variable {R M N M' N' : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M']
  [AddCommGroup N'] [Module R N'] {P : M →ₗ[R] N} {Q : M' →ₗ[R] N'}

def squareLift (F : M →ₗ[R] M') (G : N →ₗ[R] N') (sq : Q.comp F = G.comp P) :
    complex P ⟶ complex Q := by
  let f : ∀ i, (complex P).X i ⟶ (complex Q).X i
    | 0 => ModuleCat.ofHom G
    | 1 => ModuleCat.ofHom F
    | _ + 2 => 0
  apply ChainComplex.ofHom f
  intro i
  rw [complex_d,complex_d]
  cases i with
  | zero => exact congrArg ModuleCat.ofHom sq
  | succ i => exact (Limits.comp_zero).trans (Limits.zero_comp).symm

theorem free_reduction {ι : Type} [Fintype ι] [DecidableEq ι] (a : R) (v : ι → R) :
    freeTensor ι (Cyclic a) (reduce a v) = fun i => modFactor a (v i) := by
  change freeTensor ι (Cyclic a) (TensorProduct.tmul R v 1) = _
  rw [freeTensor_apply]
  funext i
  change v i • modFactor a 1 = _
  rw [← map_smul,smul_eq_mul,mul_one]

variable [Module.Projective R M] [Module.Projective R N]
  [Module.Projective R M'] [Module.Projective R N']

abbrev presentedResolution (hP : Function.Injective P) :=
  resolution P P.range.mkQ hP P.range.ker_mkQ.symm P.range.mkQ_surjective

abbrev reducedComplex (hP : Function.Injective P) (a : R) :=
  tensorResolution (ModuleCat.of R (Cyclic a)) (presentedResolution hP)

theorem reduced_kernel (hP : Function.Injective P) (a : R) :
    ((reducedComplex hP a).sc 1).g.hom.ker = CyclesMod P a := by
  let T := (tensoringRight (ModuleCat R)).obj (ModuleCat.of R (Cyclic a))
  change (T.map ((complex P).d 1 ((ComplexShape.down ℕ).next 1))).hom.ker = _
  rw [show (ComplexShape.down ℕ).next 1 = 0 by simp,complex_d]
  rfl

def torReduced (hP : Function.Injective P) (a : R) :
    ((Tor' (ModuleCat R) 1).obj (ModuleCat.of R (Presented P))).obj
      (ModuleCat.of R (Cyclic a)) ≅ ModuleCat.of R (CyclesMod P a) :=
  torCycles _ (presentedResolution hP) (resolution_no_boundaries _ _ _ _ _ _) ≪≫
    ((reducedComplex hP a).sc 1).moduleCatCyclesIso ≪≫
    (LinearEquiv.ofEq _ _ (reduced_kernel hP a)).toModuleIso

theorem torReduced_i (hP : Function.Injective P) (a : R) :
    (torReduced hP a).hom ≫ ModuleCat.ofHom (CyclesMod P a).subtype =
      (torCycles (ModuleCat.of R (Cyclic a)) (presentedResolution hP)
        (resolution_no_boundaries _ _ _ _ _ _)).hom ≫ (reducedComplex hP a).iCycles 1 := by
  simp only [torReduced,Iso.trans_hom,Category.assoc]
  exact congrArg (fun f => (torCycles (ModuleCat.of R (Cyclic a)) (presentedResolution hP)
    (resolution_no_boundaries _ _ _ _ _ _)).hom ≫ f)
    ((reducedComplex hP a).sc 1).moduleCatCyclesIso_hom_i

private theorem at_point {X Y : ModuleCat R} {f g : X ⟶ Y} (h : f = g) (x : X) : f x = g x :=
  congrArg (fun u : X ⟶ Y => u x) h

theorem torReduced_val (hP : Function.Injective P) (a : R) (x) :
    ((torReduced hP a).hom x).val =
      (reducedComplex hP a).iCycles 1 ((torCycles (ModuleCat.of R (Cyclic a))
        (presentedResolution hP) (resolution_no_boundaries _ _ _ _ _ _)).hom x) :=
  at_point (torReduced_i hP a) x

variable (F : M →ₗ[R] M') (G : N →ₗ[R] N') (sq : Q.comp F = G.comp P)

def presentedMap (sq : Q.comp F = G.comp P) :=
  ModuleCat.ofHom (P.range.mapQ Q.range G (map_relations F G sq))

theorem torReduced_natural (hP : Function.Injective P) (hQ : Function.Injective Q) (a : R) :
    ((Tor' (ModuleCat R) 1).map (presentedMap F G sq)).app (ModuleCat.of R (Cyclic a)) ≫
      (torReduced hQ a).hom = (torReduced hP a).hom ≫ ModuleCat.ofHom (mapCycles F G sq a) := by
  let Y := ModuleCat.of R (Cyclic a)
  let φ := squareLift F G sq
  have hπ : φ.f 0 ≫ (presentedResolution hQ).π.f 0 =
      (presentedResolution hP).π.f 0 ≫ presentedMap F G sq := by
    ext x
    rfl
  have h := torCycles_natural Y (presentedMap F G sq) (presentedResolution hP)
    (presentedResolution hQ) φ hπ (resolution_no_boundaries _ _ _ _ _ _)
    (resolution_no_boundaries _ _ _ _ _ _)
  let ψ := (((tensoringRight (ModuleCat R)).obj Y).mapHomologicalComplex
    (ComplexShape.down ℕ)).map φ
  ext x
  change ((torReduced hQ a).hom (((Tor' (ModuleCat R) 1).map (presentedMap F G sq)).app Y x)).val = _
  rw [torReduced_val]
  have hx := at_point h x
  simp only [ModuleCat.comp_apply] at hx
  have hi := at_point (cyclesMap_i ψ 1) ((torCycles Y (presentedResolution hP)
    (resolution_no_boundaries _ _ _ _ _ _)).hom x)
  exact (congrArg (fun y => (reducedComplex hQ a).iCycles 1 y) hx).trans
    (hi.trans (congrArg (fun y => (ψ.f 1) y) (torReduced_val hP a x).symm))

variable [IsDomain R] [Module.IsTorsionFree R N] [Module.IsTorsionFree R N'] {a : R}

def torAnn (hP : Function.Injective P) (ha : a ≠ 0) :
    ((Tor' (ModuleCat R) 1).obj (ModuleCat.of R (Presented P))).obj
      (ModuleCat.of R (Cyclic a)) ≅ ModuleCat.of R (Ann a (Presented P)) :=
  torReduced hP a ≪≫ (cycleEquiv hP ha).toModuleIso

theorem torAnn_natural (hP : Function.Injective P) (hQ : Function.Injective Q)
    (ha : a ≠ 0) (x : ((Tor' (ModuleCat R) 1).obj
      (ModuleCat.of R (Presented P))).obj (ModuleCat.of R (Cyclic a))) :
    ((torAnn hQ ha).hom (((Tor' (ModuleCat R) 1).map
      (presentedMap F G sq)).app (ModuleCat.of R (Cyclic a)) x)).val =
      presentedMap F G sq ((torAnn hP ha).hom x).val := by
  have hx := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (torReduced_natural F G sq hP hQ a)) x
  change (cycleEquiv hQ ha (_ : CyclesMod Q a)).val = _
  exact (congrArg (fun y => (cycleEquiv hQ ha y).val) hx).trans
    (cycle_natural F G sq hP hQ ha _)

end
end Incidence.DiamondRepresentation.Terminal.Presentation
