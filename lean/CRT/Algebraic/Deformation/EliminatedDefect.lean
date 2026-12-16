module

public import CRT.Algebraic.Deformation.StagedObstruction
public import CRT.Algebraic.Deformation.PortMatching

/-! # Elimination preserves the entire obstruction space -/

@[expose] public section
noncomputable section
namespace Incidence.Gluing
open LinearMap
variable {R X Y H U V W : Type} [CommRing R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup H] [Module R H]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]
  {A : X →ₗ[R] Y} {D : X →ₗ[R] H} {B : U →ₗ[R] V} {E : U →ₗ[R] W}

theorem roundtrip (p : Comparison A D B E) (q : Comparison B E A D)
    (h : ∀ x, D (q.state (p.state x)) = D x) (c : Defect A D) :
    q.transport (p.transport c) = c := by
  obtain ⟨x,rfl⟩ := represented _ _ c
  rw [p.natural,q.natural]
  exact congrArg (range (adjust A D)).mkQ
    (show D.rangeRestrict (q.state (p.state x)) = D.rangeRestrict x from Subtype.ext (h x))

/-- No inverse on internal states or output spaces is required. -/
def change (p : Comparison A D B E) (q : Comparison B E A D)
    (h : ∀ x, D (q.state (p.state x)) = D x)
    (k : ∀ u, E (p.state (q.state u)) = E u) : Defect A D ≃ₗ[R] Defect B E :=
  LinearEquiv.ofLinearMap p.transport q.transport
    (LinearMap.ext (roundtrip q p k)) (LinearMap.ext (roundtrip p q h))

/- Present an eliminated map by adjoining an invertible internal block J,
internal forcing N and observation O. -/
section Block
variable (J : X ≃ₗ[R] X) (N : U →ₗ[R] X) (O : X →ₗ[R] Y) (M : U →ₗ[R] H)

def raw : (X × U) →ₗ[R] (X × Y) :=
  ((J.toLinearMap.comp (fst _ _ _)) + N.comp (snd _ _ _)).prod (O.comp (fst _ _ _))

def solved : U →ₗ[R] X := J.symm.toLinearMap.comp (-N)

def eliminate : Comparison (raw J N O) (M.comp (snd _ X U)) (O.comp (solved J N)) M where
  state := snd _ _ _
  signal := LinearMap.id
  output := snd _ _ _ - O.comp (J.symm.toLinearMap.comp (fst _ _ _))
  match_eq _ := rfl
  local_eq a := by
    change O (J.symm (-N a.2)) = O a.1 - O (J.symm (J a.1 + N a.2))
    rw [map_add,J.symm_apply_apply,map_add,map_neg,map_neg,sub_add_eq_sub_sub,sub_self,zero_sub]

def restore : Comparison (O.comp (solved J N)) M (raw J N O) (M.comp (snd _ X U)) where
  state := (solved J N).prod LinearMap.id
  output := inr _ _ _
  signal := LinearMap.id
  match_eq _ := rfl
  local_eq u := Prod.ext (show J (J.symm (-N u)) + N u = 0 by
    rw [J.apply_symm_apply,neg_add_cancel]) rfl

def eliminationEquiv :
    Defect (raw J N O) (M.comp (snd _ X U)) ≃ₗ[R] Defect (O.comp (solved J N)) M :=
  change (eliminate J N O M) (restore J N O M) (fun _ => rfl) (fun _ => rfl)
end Block
end Incidence.Gluing

namespace Incidence.PortJet
open Gluing LinearMap
variable {R V L U H : Type} [CommRing R] [AddCommGroup U] [Module R U]
  [AddCommGroup H] [Module R H] {P : RootedPorts V} (D : P.Decorated L)
  (p : Rules L R) (wf : WellFounded P.toOperandPorts.Depends)
  (z : V → Bank R) (T : U →ₗ[R] External V R) (M : U →ₗ[R] H)

def fullSystem := raw (internalEquiv D p wf z)
  ((jacobian D p z).comp (external.comp T)) (copy R R P.output)

theorem fullSystem_apply (x : V → R) (u : U) :
    fullSystem D p wf z T (x,u) = (jacobian D p z (correction x (T u)),x ∘ P.output) := by
  have e : correction x (T u) = pack x 0 0 + external (T u) := by
    funext v
    exact Prod.ext (add_zero _).symm (zero_add (T u v)).symm
  rw [e,map_add]
  rfl

def fullEquiv :
    Defect (fullSystem D p wf z T) (M.comp (snd _ (V → R) U)) ≃ₗ[R]
      Defect ((PortJet.read D p wf z).comp T) M :=
  eliminationEquiv (internalEquiv D p wf z) ((jacobian D p z).comp (external.comp T))
    (copy R R P.output) M

end Incidence.PortJet
