module

public import CRT.Algebraic.Deformation.InterfaceMaps
public import CRT.Algebraic.Deformation.BoundaryLifts

/-! # Matching admissible external banks after internal elimination -/

@[expose] public section
noncomputable section
namespace Incidence.PortJet
open Polynomial Gluing
variable {V W R L U H : Type} [CommRing R] [AddCommGroup U] [Module R U]
  [AddCommGroup H] [Module R H] {P : RootedPorts V} {Q : RootedPorts W}
  (D : P.Decorated L) (p : Rules L R) (wf : WellFounded P.toOperandPorts.Depends)
  (T : U →ₗ[R] External V R) (M : U →ₗ[R] H)

/-- This equality is between an obstruction on external signals and feasibility
of the original equations at every vertex and every coefficient through n. -/
theorem matched (a : V → Bank R[X]) (n : ℕ) (hn : 0 < n)
    (low : ∀ k < n, rowCoeff D p a k = 0) (y : Fin P.outputCount → R) (u : U)
    (localLift : PortJet.read D p wf (termAt a 0) (T u) = demand D p wf a n y) :
    obstruction ((PortJet.read D p wf (termAt a 0)).comp T) M u = 0 ↔
    ∃ v x, M v = 0 ∧ x ∘ P.output = y ∧
      ∀ k ≤ n, rowCoeff D p (extendArc a n (correction x (T v))) k = 0 := by
  rw [vanish]
  simp only [LinearMap.comp_apply,localLift]
  have h := boundary_lift D p wf (T.comp (LinearMap.ker M).subtype) a n hn low y
  constructor
  · rintro ⟨v,e,m⟩
    obtain ⟨w,x,hx,r⟩ := h.mpr ⟨⟨v,m⟩,e⟩
    exact ⟨w.val,x,w.property,hx,r⟩
  · rintro ⟨v,x,m,hx,r⟩
    obtain ⟨w,e⟩ := h.mp ⟨⟨v,m⟩,x,hx,r⟩
    exact ⟨w.val,e,w.property⟩

variable {D} {E : Q.Decorated L}

/-- A decorated port morphism induces a comparison on the exact sequence.
The bank and its matching policy stay fixed when tied copies are made. -/
def comparison (f : D.Map E) (wq : WellFounded Q.toOperandPorts.Depends)
    (S : U →ₗ[R] External W R) (z : W → Bank R) :
    Comparison ((PortJet.read E p wq z).comp S) M
      ((PortJet.read D p wf (z ∘ f.vertex)).comp ((copy R (R × R) f.vertex).comp S)) M where
  state := LinearMap.id
  output := copy R R (Fin.cast f.count)
  signal := LinearMap.id
  local_eq u := read_pull p wf f wq z (S u)
  match_eq _ := rfl

/-- Reflection holds even when the underlying vertex map misses dead vertices. -/
theorem reflect (f : D.Map E) (wq : WellFounded Q.toOperandPorts.Depends)
    (S : U →ₗ[R] External W R) (z : W → Bank R) (u : U) :
    obstruction ((PortJet.read D p wf (z ∘ f.vertex)).comp
      ((copy R (R × R) f.vertex).comp S)) M u = 0 ↔
    obstruction ((PortJet.read E p wq z).comp S) M u = 0 := by
  rw [vanish,vanish]
  have eq (v : U) : PortJet.read D p wf (z ∘ f.vertex) (copy R (R × R) f.vertex (S v)) =
      PortJet.read E p wq z (S v) ∘ Fin.cast f.count := read_pull p wf f wq z (S v)
  simp only [LinearMap.comp_apply,eq]
  constructor
  · rintro ⟨v,h,m⟩
    refine ⟨v,funext fun j => ?_,m⟩
    obtain ⟨i,rfl⟩ := (finCongr f.count).surjective j
    exact congrFun h i
  · rintro ⟨v,h,m⟩
    exact ⟨v,by rw [h],m⟩

end Incidence.PortJet
