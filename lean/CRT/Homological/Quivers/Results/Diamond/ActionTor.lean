module

public import CRT.Homological.Quivers.Results.Diamond.PresentedTor

@[expose] public section

namespace Incidence.DiamondRepresentation.Terminal

open Polynomial CategoryTheory Presentation

noncomputable section

abbrev FrameIndex := Fin 4 ⊕ Fin 2 ⊕ Fin 3

def toFrame (R : Type) [CommRing R] : (FrameIndex → R) ≃ₗ[R] Frame R where
  toFun x := (fun i => x (.inl i),fun i => x (.inr (.inl i)),
    x (.inr (.inr 0)),x (.inr (.inr 1)),x (.inr (.inr 2)))
  invFun x := Sum.elim x.1 (Sum.elim x.2.1 ![x.2.2.1,x.2.2.2.1,x.2.2.2.2])
  left_inv x := by
    funext i
    rcases i with (i|i|i)
    · rfl
    · rfl
    · fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flatten (R : Type) [CommRing R] :
    MatrixFour R ≃ₗ[R] (Fin 4 × Fin 4 → R) where
  toFun x i := x i.1 i.2
  invFun x := Matrix.of (fun i j => x (i,j))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def frameDifferential {R : Type} [CommRing R] (z c : R) (hc : c+c = 1) :
    (FrameIndex → R) →ₗ[R] (Fin 4 × Fin 4 → R) :=
  (flatten R).toLinearMap.comp
    ((sharedTerminalImage (z*(z-1)) (z*(z+1))).toSubmodule.subtype.comp
      ((frameMap z c hc).comp (toFrame R).toLinearMap))

abbrev imageModule := (sharedTerminalImage sharedMinus sharedPlus).toSubmodule
abbrev actionCokernel := MatrixFour ParameterRing ⧸ imageModule

def quotientMap := imageModule.mkQ.comp (flatten ParameterRing).symm.toLinearMap

def polynomialDifferential :=
  frameDifferential (X : ParameterRing) (C (1/2)) (by rw [← C_add]; norm_num)

def numericalDifferential (z : ℂ) := frameDifferential z (1/2) (by norm_num)

theorem differential_exact :
    Function.Injective polynomialDifferential ∧ polynomialDifferential.range = quotientMap.ker ∧
      Function.Surjective quotientMap := by
  refine ⟨fun x y h => ?_,?_,imageModule.mkQ_surjective.comp (flatten ParameterRing).symm.surjective⟩
  · apply (toFrame ParameterRing).injective
    apply polynomialFrame.injective
    apply Subtype.ext
    exact (flatten ParameterRing).injective h
  · rw [quotientMap,LinearMap.ker_comp,Submodule.ker_mkQ]
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (polynomialFrame (toFrame ParameterRing x)).property
    · intro hy
      let p : sharedTerminalImage sharedMinus sharedPlus := ⟨(flatten ParameterRing).symm y,hy⟩
      obtain ⟨x,hx⟩ := ((toFrame ParameterRing).trans polynomialFrame).surjective p
      refine ⟨x,?_⟩
      exact (congrArg (fun m : sharedTerminalImage sharedMinus sharedPlus =>
        flatten ParameterRing m.val) hx).trans ((flatten ParameterRing).apply_symm_apply y)

theorem differential_square (z : ℂ) (p : FrameIndex → ParameterRing) :
    (fun i => (polynomialDifferential p i).eval z) =
      numericalDifferential z (fun j => (p j).eval z) := by
  have he := comparison_square z (toFrame ParameterRing p)
  exact congrArg (flatten ℂ) he

def numericalKernelEquiv (z : ℂ) :
    (numericalDifferential z).ker ≃ₗ[ℂ] (frameMap z (1/2) (by norm_num)).ker := by
  refine (toFrame ℂ).ofSubmodules _ _ ?_
  ext y
  obtain ⟨x,rfl⟩ := (toFrame ℂ).surjective y
  rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply,LinearMap.mem_ker,LinearMap.mem_ker]
  let f := frameMap z (1/2) (by norm_num)
  change flatten ℂ (f (toFrame ℂ x)).val = 0 ↔ f (toFrame ℂ x) = 0
  rw [LinearEquiv.map_eq_zero_iff]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

/-- The actual ambient cokernel, including unsupported matrix positions,
has first Tor canonically identified via the frame with the quotient of
numerical relations by evaluated relations (obstruction_zero). -/
def actionTor (z : ℂ) :
    TorAt actionCokernel z ≅ atPoint z (numericalKernel z ⧸ (obstruction z).ker) :=
  freeTor z polynomialDifferential quotientMap differential_exact.1 differential_exact.2.1
    differential_exact.2.2 (numericalDifferential z) (differential_square z) ≪≫
    transport z ((numericalKernelEquiv z).trans
      ((obstruction z).quotKerEquivOfSurjective (obstruction_surjective z)).symm)

end
end Incidence.DiamondRepresentation.Terminal
