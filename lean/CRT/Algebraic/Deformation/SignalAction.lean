module

public import CRT.Algebraic.Deformation.InterfaceSymmetry
public import CRT.Algebraic.Deformation.PortMatching

/-! # Actions on eliminated signal representations -/

@[expose] public section
noncomputable section
namespace Incidence.PortJet
open Gluing
variable {V K L U H Y G : Type} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup H] [Module K H] [AddCommGroup Y] [Module K Y]
  {P : RootedPorts V} {D : P.Decorated L} (p : Rules L K)
  (wf : WellFounded P.toOperandPorts.Depends) (z : V → Bank K)
  (T : U →ₗ[K] External V K) (M : U →ₗ[K] H) (O : (V → K) →ₗ[K] Y)

/-- Allow an observer on internal signals too. A port map determines
the internal action without an equivariance premise on the solved states. -/
def signalMap (f : D.Map D) (base : z ∘ f.vertex = z)
    (r : Module.End K U) (s : Module.End K H) (t : Module.End K Y)
    (slots : ∀ v, T (r v) = T v ∘ f.vertex)
    (policy : ∀ v, M (r v) = s (M v))
    (obs : ∀ x, O (x ∘ f.vertex) = t (O x)) :
    Comparison (O.comp ((solve D p wf z).comp T)) M (O.comp ((solve D p wf z).comp T)) M where
  state := r
  output := t
  signal := s
  match_eq := policy
  local_eq v := by
    have e := solve_pull p wf f wf z (T v)
    rw [base,← slots] at e
    simp only [LinearMap.comp_apply,e,obs]

/-- Invariant forcing has a matched fixed lift precisely when the ordinary
interface obstruction vanishes. Both external and solved internal signals
are then fixed. Group laws are needed only on the parameter representation. -/
theorem fixed_signals [Group G] [Fintype G] (f : G → D.Map D)
    (base : ∀ g, z ∘ (f g).vertex = z)
    (r : G →* Module.End K U) (s : G → Module.End K H) (t : G → Module.End K Y)
    (slots : ∀ g v, T (r g v) = T v ∘ (f g).vertex)
    (policy : ∀ g v, M (r g v) = s g (M v))
    (obs : ∀ g x, O (x ∘ (f g).vertex) = t g (O x))
    (unit : (Fintype.card G : K) ≠ 0) (y : Y) (hy : ∀ g, t g y = y)
    (u : U) (localLift : O (solve D p wf z (T u)) = y) :
    obstruction (O.comp ((solve D p wf z).comp T)) M u = 0 ↔
      ∃ v, O (solve D p wf z (T v)) = y ∧ M v = 0 ∧
        ∀ g, r g v = v ∧ solve D p wf z (T v) ∘ (f g).vertex = solve D p wf z (T v) := by
  let a := fun g => signalMap p wf z T M O (f g) (base g) (r g) (s g) (t g)
    (slots g) (policy g) (obs g)
  rw [invariant_lift r a (fun _ => rfl) unit y hy u localLift]
  constructor
  · rintro ⟨v,e,m,b⟩
    refine ⟨v,e,m,fun g => ⟨b g,?_⟩⟩
    have h := solve_pull p wf (f g) wf z (T v)
    rw [base,← slots,b] at h
    exact h.symm
  exact fun ⟨v,e,m,b⟩ => ⟨v,e,m,fun g => (b g).1⟩

end Incidence.PortJet
