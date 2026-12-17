module

public import CRT.Representations.Morphisms.PortProjector
public import CRT.Representations.Summands.ActionProbes

/-! # Recovery of port intertwiners versus recovery of substitutions -/

@[expose] public section
noncomputable section
namespace Incidence.RootedPorts
open CategoryTheory Summands Probes
variable {V W k : Type} [Field k] {P : RootedPorts V} {Q : RootedPorts W}

theorem determined (b : (V → k) →ₗ[k] (V → k))
    (comm : ∀ n x, b (port P n x) = port P n (b x)) (out : Boundary P P b)
    {v : V} (h : P.Reachable v) (x : V → k) : b x v = x v := by
  obtain ⟨p⟩ := h
  induction p generalizing x with
  | root j =>
    obtain ⟨_,e⟩ := out
    rw [← j.property]
    exact e j.val x
  | @step w v _ i ih =>
    have e := ih (port P i.val.val x)
    rw [comm] at e
    simp only [port,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left i.val.isLt] at e
    rw [← i.property]
    exact e

def imageRanking (f : Substitution P P) (r : P.toOperandPorts.Ranking) :
    (imagePorts f).toOperandPorts.Ranking where
  bound := r.bound
  layer v := r.layer v.val
  increasing := by
    rintro u v ⟨i,e⟩
    exact r.increasing ⟨i,congrArg Subtype.val e⟩

variable [Fintype V] [Fintype W]

def action (P : RootedPorts V) : Rep ℕ := ⟨V → ℂ,port P⟩

def arrow (f : Substitution P Q) : action Q ⟶ action P := ⟨pull f,pull_port f⟩

abbrev probe (Q : RootedPorts W) (_ : Unit) := action Q

def observed (f : Substitution P Q) : Family ℂ (probe Q) (action Q) (action P) :=
  Probes.post (arrow f)

theorem observed_iff (b : action Q ⟶ action P) :
    (∃ f : Substitution P Q, observed f = Probes.post b) ↔
      Boundary P Q b.val ∧ ∀ v, ∃ w, ∀ x, b.val x v = x w := by
  constructor
  · rintro ⟨f,h⟩
    have e : arrow f = b := (fullyFaithful (k := ℂ) (single (probe Q) ())).injective h
    exact ((lift_iff b.val).mp ⟨f,congrArg Subtype.val e⟩).2
  · intro h
    obtain ⟨f,e⟩ := (lift_iff b.val).mpr ⟨b.property,h⟩
    exact ⟨f,congrArg (fun a : action Q ⟶ action P => Probes.post a)
      (show arrow f = b from Subtype.ext e)⟩

namespace Twin

def projectorArrow : action edges ⟶ action edges := ⟨keep,commutes⟩

theorem recovered_without_lift :
    projectorArrow ≫ projectorArrow = projectorArrow ∧
    Boundary edges edges projectorArrow.val ∧
    ¬ ∃ f : Substitution edges edges, observed f = Probes.post projectorArrow := by
  refine ⟨Subtype.ext (projector (k := ℂ)).1,(projector (k := ℂ)).2,?_⟩
  rw [observed_iff]
  exact fun h => no_lift (k := ℂ) ((lift_iff projectorArrow.val).mpr ⟨projectorArrow.property,h⟩)

end Twin
end Incidence.RootedPorts
