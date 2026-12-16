module

public import CRT.Algebraic.Deformation.StagedObstruction
public import CRT.Algebraic.Deformation.Lifting.LayerReflection

/-! # When does the interface filtration split as a representation? -/

@[expose] public section
noncomputable section
namespace Incidence.Gluing
open LinearMap BilinearTensor Module
variable {X Y H W : Type} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup H] [Module ℂ H]
  [AddCommGroup W] [Module ℂ W]
  {A : X →ₗ[ℂ] Y} {D : X →ₗ[ℂ] H} {F : X →ₗ[ℂ] W}

/-- The joint signal action may mix the first signal into the second.
Only the first observation must be autonomous. -/
structure Filtered (A : X →ₗ[ℂ] Y) (D : X →ₗ[ℂ] H) (F : X →ₗ[ℂ] W) where
  allRows : Comparison A (D.prod F) A (D.prod F)
  initial : Comparison A D A D
  same : allRows.state = initial.state

namespace Filtered
variable (p : Filtered A D F)

def tail : Comparison (joint A D) (F.comp (ker D).subtype)
    (joint A D) (F.comp (ker D).subtype) where
  state := (p.allRows.state.comp (ker D).subtype).codRestrict _ fun x =>
    mem_ker.mpr (by
      rw [comp_apply,p.same,p.initial.match_eq]
      change p.initial.signal (D x.val) = 0
      rw [mem_ker.mp x.property,map_zero])
  output := p.allRows.output
  signal := (snd _ H W).comp (p.allRows.signal.comp (inr _ H W))
  local_eq x := p.allRows.local_eq x
  match_eq x := by
    have e := congrArg Prod.snd (p.allRows.match_eq x)
    change F (p.allRows.state x) = (p.allRows.signal (D x,F x)).2 at e
    rw [mem_ker.mp x.property] at e
    exact e

theorem tail_map : Intertwines p.tail.transport p.allRows.transport (later A D F).transport := by
  intro q
  obtain ⟨x,rfl⟩ := represented _ _ q
  rw [Comparison.natural,Comparison.natural,Comparison.natural,Comparison.natural]
  rfl

theorem initial_map :
    Intertwines p.allRows.transport p.initial.transport (first A D F).transport := by
  intro q
  obtain ⟨x,rfl⟩ := represented _ _ q
  rw [Comparison.natural,Comparison.natural,Comparison.natural,Comparison.natural]
  change obstruction A D (p.allRows.state x) = obstruction A D (p.initial.state x)
  rw [p.same]

/-- Only the newly acquired obstruction space needs to be finite.
A section gives a coherent way to extend first-stage classes. -/
theorem section_iff [FiniteDimensional ℂ (Defect (joint A D) (F.comp (ker D).subtype))] :
    (∃ s : Defect A D →ₗ[ℂ] Defect A (D.prod F),
      Intertwines p.initial.transport p.allRows.transport s ∧
      ∀ x, (first A D F).transport (s x) = x) ↔
    ReflectsDepth p.tail.transport p.allRows.transport (later A D F).transport
      (finrank ℂ (Defect (joint A D) (F.comp (ker D).subtype))) :=
  (extension_section_iff _ _ _ _ _ p.tail_map p.initial_map (later_injective A D F)
    (first_surjective A D F) (successive A D F).symm).symm

end Filtered
end Incidence.Gluing
