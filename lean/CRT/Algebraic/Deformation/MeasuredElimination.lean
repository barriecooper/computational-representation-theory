module

public import CRT.Algebraic.Deformation.SignalChart
public import CRT.Algebraic.Deformation.EliminatedDefect

/-! # Equivariant internal elimination with an arbitrary linear observer -/

@[expose] public section
noncomputable section
namespace Incidence.PortJet
open Gluing Extension LinearMap
variable {V L E Q Y : Type} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup Q] [Module ℂ Q] [AddCommGroup Y] [Module ℂ Y]
  {P : RootedPorts V} {D : P.Decorated L} (p : Rules L ℂ)
  (wf : WellFounded P.toOperandPorts.Depends) (z : V → Bank ℂ)
  (T : E →ₗ[ℂ] External V ℂ) (O : (V → ℂ) →ₗ[ℂ] Y)

/-- Restore the internal unknowns and their residual forcing. -/
def expanded (D : P.Decorated L) := raw (internalEquiv D p wf z)
  ((jacobian D p z).comp (external.comp T)) O

theorem expanded_apply (x : V → ℂ) (u : E) :
    expanded p wf z T O D (x,u) = (jacobian D p z (correction x (T u)),O x) := by
  have e : correction x (T u) = pack x 0 0 + external (T u) := by
    funext v
    exact Prod.ext (add_zero _).symm (zero_add (T u v)).symm
  rw [e,map_add]
  rfl

theorem expanded_detect (inj : Function.Injective (measuredResponse p wf z T O D))
    (a : (V → ℂ) × E) (h : expanded p wf z T O D a = 0) : a.2 = 0 := by
  obtain ⟨x,u⟩ := a
  rw [expanded_apply] at h
  have e : solve D p wf z (T u) = x := (solve_iff _ _ _ _ _ _).mpr (congrArg Prod.fst h)
  apply inj
  rw [map_zero]
  change O (solve D p wf z (T u)) = 0
  rw [e]
  exact congrArg Prod.snd h

/-- The full state and target substitutions act by the very same pullback
on internal values and residual rows. No arbitrary action on those rows. -/
def expandedAction (π : E →ₗ[ℂ] Q) (f : D.Map D) (base : z ∘ f.vertex = z)
    (a : Pair ℂ E Q) (t : Module.End ℂ Y)
    (slots : ∀ x, T (a.1 x) = T x ∘ f.vertex)
    (policy : ∀ x, π (a.1 x) = a.2 (π x))
    (obs : ∀ x, O (x ∘ f.vertex) = t (O x)) :
    Filtered (expanded p wf z T O D) (π.comp (snd _ (V → ℂ) E)) (snd _ _ _) := by
  let pull := copy ℂ ℂ f.vertex
  let A := expanded p wf z T O D
  have square (v : (V → ℂ) × E) :
      A ((pull.prodMap a.1) v) = (pull.prodMap t) (A v) := by
    obtain ⟨x,u⟩ := v
    change expanded p wf z T O D (x ∘ f.vertex,a.1 u) =
      (pull.prodMap t) (expanded p wf z T O D (x,u))
    rw [expanded_apply,expanded_apply,slots]
    have e := jacobian_pull p f z (correction x (T u))
    rw [base] at e
    exact Prod.ext e (obs x)
  exact ⟨⟨_,_,a.2.prodMap a.1,square,fun v => Prod.ext (policy v.2) rfl⟩,
    ⟨_,_,a.2,square,fun v => policy v.2⟩,rfl⟩

/-- Even without detection, projecting to slots identifies each defect.
The output correction is the Schur complement from the elimination theorem. -/
def expandedEquiv (D : P.Decorated L) (π : E →ₗ[ℂ] Q) :
    Defect (expanded p wf z T O D) (π.comp (snd _ (V → ℂ) E)) ≃ₗ[ℂ]
      Defect (measuredResponse p wf z T O D) π :=
  eliminationEquiv (internalEquiv D p wf z) ((jacobian D p z).comp (external.comp T)) O π

theorem expanded_class (π : E →ₗ[ℂ] Q) (x : (V → ℂ) × E) :
    expandedEquiv p wf z T O D π (obstruction _ _ x) =
      obstruction (measuredResponse p wf z T O D) π x.2 :=
  (eliminate (internalEquiv D p wf z) ((jacobian D p z).comp (external.comp T)) O π).natural x


/-- Elimination is a comparison of the paired actions, with no faithfulness
or dimension requirement. It suffices to track the slot component. -/
def eliminationBridge {I : Type} (π : E →ₗ[ℂ] Q)
    (f : I → Filtered (expanded p wf z T O D)
      (π.comp (snd _ (V → ℂ) E)) (snd _ _ _))
    (g : I → Filtered (measuredResponse p wf z T O D) π LinearMap.id)
    (track : ∀ i x, ((f i).initial.state x).2 = (g i).initial.state x.2) :
    Bridge (staged f).π (staged f).act (staged g).π (staged g).act := by
  let M := π.prod (LinearMap.id : E →ₗ[ℂ] E)
  let A := expanded p wf z T O D
  let B := measuredResponse p wf z T O D
  let r := snd ℂ (V → ℂ) E
  have joint_eq (x : (V → ℂ) × E) :
      expandedEquiv p wf z T O D M (obstruction A ((π.comp r).prod r) x) =
      obstruction B M x.2 := expanded_class p wf z T O M x
  refine ⟨expandedEquiv p wf z T O D M,expandedEquiv p wf z T O D π,?_,?_,?_⟩
  · intro x
    obtain ⟨u,rfl⟩ := represented A ((π.comp r).prod r) x
    change (Gluing.first B π LinearMap.id).transport (expandedEquiv p wf z T O D M _) =
      expandedEquiv p wf z T O D π ((Gluing.first A (π.comp r) r).transport _)
    rw [joint_eq,Comparison.natural,Comparison.natural]
    exact (expanded_class p wf z T O π u).symm
  · intro i x
    obtain ⟨u,rfl⟩ := represented A ((π.comp r).prod r) x
    change (g i).allRows.transport (expandedEquiv p wf z T O D M _) =
      expandedEquiv p wf z T O D M ((f i).allRows.transport _)
    rw [joint_eq,Comparison.natural,Comparison.natural,joint_eq,(f i).same,(g i).same,track]
  · intro i x
    obtain ⟨u,rfl⟩ := represented A (π.comp r) x
    change (g i).initial.transport (expandedEquiv p wf z T O D π _) =
      expandedEquiv p wf z T O D π ((f i).initial.transport _)
    rw [expanded_class,Comparison.natural,Comparison.natural,expanded_class,track]

end Incidence.PortJet
