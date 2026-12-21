module

public import CRT.Representations.Morphisms.PortProjector
public import CRT.Representations.Summands.ActionProbes

/-! # Recovery of port intertwiners versus recovery of substitutions

An intertwiner can be visible on probes yet have no lift to a substitution. Reachability from
the outputs propagates the single-coordinate condition to the interior, where testing the
constant signal removes the remaining zero-row possibility.
-/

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

/-- Each reachable row follows an output path or vanishes at a missing port. -/
theorem row_or_zero (b : (W → k) →ₗ[k] (V → k))
    (comm : ∀ n x, b (port Q n x) = port P n (b x)) (out : Boundary P Q b)
    {v : V} (h : P.Reachable v) :
    (∀ x, b x v = 0) ∨ ∃ w, ∀ x, b x v = x w := by
  obtain ⟨p⟩ := h
  induction p with
  | root j =>
    obtain ⟨e,a⟩ := out
    rw [← j.property]
    exact Or.inr ⟨_,a j.val⟩
  | @step w v _ i ih =>
    have eq (x : W → k) : b x v = b (port Q i.val.val x) w := by
      rw [comm]
      simp only [port,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left i.val.isLt]
      exact congrArg (b x) i.property.symm
    rcases ih with z|⟨u,r⟩
    · exact Or.inl fun x => (eq x).trans (z _)
    by_cases a : i.val.val < Q.arity u
    · right
      refine ⟨Q.operand u ⟨_,a⟩,fun x => ?_⟩
      rw [eq,r]
      simp [port,a]
    left
    intro x
    rw [eq,r]
    simp [port,a]

/-- If every source vertex is reachable, a boundary preserving port intertwiner lifts precisely
when it preserves the constant one signal. Reachability is used to reduce each row to zero or
evaluation. -/
theorem reachable_lift (b : (W → k) →ₗ[k] (V → k))
    (comm : ∀ n x, b (port Q n x) = port P n (b x)) (out : Boundary P Q b)
    (all : ∀ v, P.Reachable v) :
    (∃ f : Substitution P Q, pull f = b) ↔ b (fun _ => 1) = fun _ => 1 := by
  constructor
  · rintro ⟨f,rfl⟩
    rfl
  intro e
  apply (lift_iff b).mpr
  refine ⟨comm,out,fun v => ?_⟩
  exact (row_or_zero b comm out (all v)).resolve_left fun z =>
    one_ne_zero (α := k) ((congrFun e v).symm.trans (z _))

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

/-- The twin diagram supplies an idempotent respecting the boundary whose observed family comes
from no substitution. Arrow reconstruction and recovery of syntax impose distinct
requirements. -/
theorem recovered_without_lift :
    projectorArrow ≫ projectorArrow = projectorArrow ∧
    Boundary edges edges projectorArrow.val ∧
    ¬ ∃ f : Substitution edges edges, observed f = Probes.post projectorArrow := by
  refine ⟨Subtype.ext (projector (k := ℂ)).1,(projector (k := ℂ)).2,?_⟩
  rw [observed_iff]
  exact fun h => no_lift (k := ℂ) ((lift_iff projectorArrow.val).mpr ⟨projectorArrow.property,h⟩)

end Twin
end Incidence.RootedPorts
