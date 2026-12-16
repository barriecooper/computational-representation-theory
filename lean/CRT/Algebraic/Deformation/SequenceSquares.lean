module

public import CRT.Algebraic.Deformation.InterfaceMaps
public import CRT.Representations.Morphisms.Linear

/-! # The naturality squares of the interface sequence -/

@[expose] public section
noncomputable section
namespace Incidence.Gluing.Comparison
open LinearMap LinearRepresentation

variable {R X Y H U V W : Type} [CommRing R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup H] [Module R H]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]
  {A : X →ₗ[R] Y} {D : X →ₗ[R] H} {B : U →ₗ[R] V} {E : U →ₗ[R] W}
  (f : Comparison A D B E)

theorem onLocal : (f.state,f.output) ∈ squares A B := f.local_eq

theorem onSignal : (f.state,f.signal) ∈ squares D E := f.match_eq

theorem onJoint : (kernel (transpose f.onSignal),f.output) ∈ squares (joint A D) (joint B E) :=
  fun x => f.local_eq x

theorem inclusion :
    (kernel (transpose f.onJoint),kernel (transpose f.onLocal)) ∈
      squares (includeKer A D) (includeKer B E) := fun _ => rfl

theorem adjustment :
    (kernel (transpose f.onLocal),f.cochain.f₁) ∈ squares (adjust A D) (adjust B E) :=
  fun x => LinearMap.congr_fun f.cochain.map₀ x

theorem middle :
    (f.cochain.f₁,cokernel (transpose f.onJoint)) ∈ squares (descend A D) (descend B E) :=
  fun x => (f.connecting x).symm

theorem projection :
    (cokernel (transpose f.onJoint),cokernel (transpose f.onLocal)) ∈
      squares (forget A D) (forget B E) := by
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ y => rfl

theorem onDefect : f.transport = cokernel (transpose f.adjustment) := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ y => rfl

end Incidence.Gluing.Comparison
