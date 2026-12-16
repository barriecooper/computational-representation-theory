module

public import CRT.Algebraic.Deformation.PortJet
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Boundary obstruction after triangular elimination -/

@[expose] public section

namespace Incidence.PortJet
noncomputable section
variable {V L R : Type} [CommRing R] {P : RootedPorts V}
    (D : P.Decorated L) (p : Rules L R)
    (wf : WellFounded P.toOperandPorts.Depends) (z : V → Bank R)

abbrev Target (P : RootedPorts V) (R : Type) := (V → R) × (Fin P.outputCount → R)

/-- Internal variations with both external banks held fixed. -/
def augmented : (V → R) →ₗ[R] Target P R :=
  (internalMap D p z).prod (copy R R P.output)

def mismatch : Target P R →ₗ[R] (Fin P.outputCount → R) :=
  LinearMap.snd R _ _ -
    (copy R R P.output).comp ((internalEquiv D p wf z).symm.toLinearMap.comp
      (LinearMap.fst R _ _))

theorem exact_boundary :
    (mismatch D p wf z).ker = (augmented D p z).range := by
  ext u
  rw [LinearMap.mem_ker]
  change u.2 - ((internalEquiv D p wf z).symm u.1 ∘ P.output) = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h
    exact ⟨_,Prod.ext ((internalEquiv D p wf z).apply_symm_apply u.1) h.symm⟩
  rintro ⟨x,rfl⟩
  change x ∘ P.output =
    (internalEquiv D p wf z).symm (internalEquiv D p wf z x) ∘ P.output
  rw [LinearEquiv.symm_apply_apply]

/-- Adding ordered output constraints leaves precisely an output bank
of obstruction classes, including independent repeated output requests. -/
def boundaryCoker : (Target P R ⧸ (augmented D p z).range) ≃ₗ[R]
    (Fin P.outputCount → R) := by
  rw [← exact_boundary D p wf z]
  apply LinearMap.quotKerEquivOfSurjective
  intro y
  refine ⟨(0,y),?_⟩
  change y - copy R R P.output ((internalEquiv D p wf z).symm 0) = y
  rw [map_zero,map_zero,sub_zero]

end
end Incidence.PortJet
