module

public import CRT.Algebraic.Deformation.BoundaryResponse
public import CRT.Representations.Unfolding.FullForest

/-! # Eliminated parameter responses on the two stages of a forest fold -/

@[expose] public section

namespace Incidence
namespace PortJet
noncomputable section
variable {V W L R : Type} [CommRing R] {P : RootedPorts V} {Q : RootedPorts W}
  (D : P.Decorated L) (p : Rules L R) (wf : WellFounded P.toOperandPorts.Depends)
  (z : V → Bank R)

abbrev External (V R : Type) := V → R × R

def external : External V R →ₗ[R] (V → Bank R) where
  toFun a v := (0,a v)
  map_add' := by intros; funext; exact Prod.ext (add_zero _).symm rfl
  map_smul' := by intros; funext; exact Prod.ext (smul_zero _).symm rfl

/-- Solve for the internal correction with zero residual forcing. -/
def solve : External V R →ₗ[R] (V → R) :=
  (internalEquiv D p wf z).symm.toLinearMap.comp (-((jacobian D p z).comp external))

theorem solve_iff (a : External V R) (x : V → R) :
    solve D p wf z a = x ↔ jacobian D p z (pack x (fun v => (a v).1) (fun v => (a v).2)) = 0 := by
  have e : pack x (fun v => (a v).1) (fun v => (a v).2) = pack x 0 0 + external a := by
    funext v
    exact Prod.ext (add_zero _).symm (zero_add (a v)).symm
  rw [e,map_add,add_eq_zero_iff_eq_neg]
  conv => rhs; rw [eq_comm]
  exact (internalEquiv D p wf z).symm_apply_eq

def read : External V R →ₗ[R] (Fin P.outputCount → R) :=
  (copy R R P.output).comp (solve D p wf z)

variable {D} {E : Q.Decorated L}

theorem solve_pull (f : D.Map E) (wq : WellFounded Q.toOperandPorts.Depends)
    (u : W → Bank R) (a : External W R) :
    solve D p wf (u ∘ f.vertex) (a ∘ f.vertex) = solve E p wq u a ∘ f.vertex := by
  apply (solve_iff _ _ _ _ _ _).mpr
  have h := (solve_iff E p wq u a _).mp rfl
  exact (jacobian_pull p f u _).trans (congrArg (fun r => r ∘ f.vertex) h)

theorem read_pull (f : D.Map E) (wq : WellFounded Q.toOperandPorts.Depends)
    (u : W → Bank R) (a : External W R) :
    read D p wf (u ∘ f.vertex) (a ∘ f.vertex) =
      read E p wq u a ∘ Fin.cast f.count := by
  funext j
  change solve D p wf _ _ (P.output j) = solve E p wq _ _ (Q.output _)
  rw [solve_pull p wf f wq,f.output]
  rfl

/-- Any linear choice of allowed external directions can be tied. -/
theorem image_le {A B C : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (J : B →ₗ[R] C) (tie : A →ₗ[R] B) : (J.comp tie).range ≤ J.range := by
  rintro _ ⟨x,rfl⟩
  exact ⟨tie x,rfl⟩

def forgetObstruction {A B C : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (J : B →ₗ[R] C) (tie : A →ₗ[R] B) :
    (C ⧸ (J.comp tie).range) →ₗ[R] (C ⧸ J.range) :=
  (J.comp tie).range.mapQ J.range LinearMap.id (image_le J tie)

theorem lost {A B C : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (J : B →ₗ[R] C) (tie : A →ₗ[R] B) (y : C) :
    forgetObstruction J tie ((J.comp tie).range.mkQ y) = 0 ↔ y ∈ J.range :=
  Submodule.Quotient.mk_eq_zero _
end
end PortJet

namespace OperandDAG
variable {V I S L : Type} [Fintype V] (D : OperandDAG V I S L)

def copyPorts (C : V → Type) (step : ∀ v (i : D.Port v), C v → C (D.operand v i))
    (root : ∀ j, C (D.output j)) : RootedPorts (Σ v, C v) where
  arity x := (D.node x.1).arity
  operand x i := ⟨_,step _ i x.2⟩
  outputCount := D.outputCount
  output j := ⟨_,root j⟩

def fullPorts := D.copyPorts D.Path (fun _ => D.extendPath) (fun j => .root ⟨j,rfl⟩)
def sharedPorts := D.copyPorts D.UnfoldCopy (fun _ => D.extendCopy)
  (fun j => D.copyOfPath (.root ⟨j,rfl⟩))
def coveredPorts := D.copyPorts D.ReachCopy
  (fun _ i p => ⟨PUnit.unit,p.property.elim fun path => ⟨D.extendPath i path⟩⟩)
  (fun j => ⟨PUnit.unit,⟨.root ⟨j,rfl⟩⟩⟩)

def fullLabels : D.fullPorts.Decorated (OperandNode I S L) := ⟨D.node ∘ Sigma.fst⟩
def sharedLabels : D.sharedPorts.Decorated (OperandNode I S L) := ⟨D.node ∘ Sigma.fst⟩
def coveredLabels : D.coveredPorts.Decorated (OperandNode I S L) := ⟨D.node ∘ Sigma.fst⟩

def leafMap : D.fullLabels.Map D.sharedLabels where
  vertex := D.shareLeaves.vertex PUnit.unit
  arity _ := rfl
  operand x i := by
    change Sigma.mk _ (D.extendCopy i (D.copyOfPath x.2)) = Sigma.mk _ (D.copyOfPath _)
    unfold extendCopy
    rw [D.gate_path_copy ⟨x.1,D.gate_of_operand i⟩ x.2]
    rfl
  count := rfl
  output _ := rfl
  label _ := rfl

def gateMap : D.sharedLabels.Map D.coveredLabels where
  vertex := D.fold.vertex PUnit.unit
  arity _ := rfl
  operand _ _ := congrArg (Sigma.mk _) (Subsingleton.elim _ _)
  count := rfl
  output _ := D.fold_output _
  label _ := rfl

def forestFold := D.gateMap.comp D.leafMap

theorem covered : Function.Surjective D.forestFold.vertex :=
  D.fullFold_surjective.1 PUnit.unit

theorem copies_wf (C : V → Type) (step : ∀ v (i : D.Port v), C v → C (D.operand v i))
    (root : ∀ j, C (D.output j)) :
    WellFounded (D.copyPorts C step root).toOperandPorts.Depends :=
  (measure fun x : Σ v, C v => (D.rank x.1).val).wf.mono (by
    rintro _ v ⟨i,rfl⟩
    exact D.operand_lt v.1 i)

open PortJet in
theorem forest_response {R : Type} [CommRing R] (p : Rules (OperandNode I S L) R)
    (z : (Σ v, D.ReachCopy v) → Bank R) (a : External (Σ v, D.ReachCopy v) R) :
    read D.fullLabels p (D.copies_wf _ _ _) (z ∘ D.forestFold.vertex)
      (a ∘ D.forestFold.vertex) = read D.coveredLabels p (D.copies_wf _ _ _) z a :=
  read_pull p _ D.forestFold _ z a

end OperandDAG
end Incidence
