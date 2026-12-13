module

public import CRT.Algebraic.Deformation.Lifting.JetFiltration
public import CRT.Homological.Quivers.Results.Diamond.JetLifts
public import CRT.Homological.Quivers.Results.Diamond.SquareTor

@[expose] public section

namespace Incidence.BilinearTensor

open CategoryTheory Polynomial DiamondRepresentation DiamondRepresentation.Terminal.Presentation
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) (z : ℂ)

def intrinsicPencilTor (m : ℕ) :
    ((Tor' (ModuleCat ParameterRing) 1).obj (ModuleCat.of ParameterRing (PencilCoker B))).obj
      (ModuleCat.of ParameterRing (Jet z m)) ≅
      ModuleCat.of ParameterRing (Ann (uniformizer z ^ m) (PencilCoker B)) :=
  torAnn (pencil_injective B) (pow_ne_zero m (uniformizer_ne z))

/-- The image of reduction from length m+1 to length one is the intrinsic
chain layer, in the constant-column coordinates of the presentation. -/
theorem pencil_lifts_iff (x : CyclesMod B.charmatrix.mulVecLin (uniformizer z)) (m : ℕ) :
    Lifts x m ↔ (pencilPresentation B).symm
      (cycleEquiv (pencil_injective B) (uniformizer_ne z) x).val ∈ jetLayer B z m := by
  let y := cycleEquiv (pencil_injective B) (uniformizer_ne z) x
  let F : Module.End ℂ (ι → ℂ) := B.toLin' - z • 1
  let e := pencilPresentation B
  have he (k : ℕ) (v) : uniformizer z ^ k • e v = e ((F^k) v) :=
    pencil_primary_action B z k v
  rw [lifts_iff (pencil_injective B) (uniformizer_ne z)]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨v,rfl⟩ := e.surjective w
    rw [he] at hw
    refine ⟨v,?_,e.eq_symm_apply.mpr hw⟩
    change (F^(m+1)) v = 0
    apply e.injective
    rw [← he,pow_succ',mul_smul,he,hw,map_zero]
    exact y.property
  · rintro ⟨v,_,hv⟩
    exact ⟨e v,(he m v).trans (e.eq_symm_apply.mp hv)⟩

end
end Incidence.BilinearTensor
