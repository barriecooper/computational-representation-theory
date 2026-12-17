module

public import CRT.Representations.Summands.ProbeMatrices
public import Mathlib.RingTheory.Finiteness.Basic

/-! # Finite support and the quotient on arrows -/

@[expose] public section
noncomputable section
namespace Incidence.Probes
open CategoryTheory CategoryTheory.Preadditive MulOpposite
universe u
variable {C : Type u} [Category.{0} C] [Preadditive C]
  {X Y : C} {T J : Type} {P : T → C} (p : ∀ i, Point (P i))
  [Fintype J] (R : Resolution P X J)

include R in
theorem same_matrices (f g : X ⟶ Y) :
    matrices p X Y f = matrices p X Y g ↔ negligible (f - g) := by
  rw [← matrix_kernel p R,AddMonoidHom.mem_ker,map_sub]
  exact (sub_eq_zero (a := matrices p X Y f) (b := matrices p X Y g)).symm

theorem generators_span (sep : Separated P) (i : T) :
    Submodule.span (p i).Dᵐᵒᵖ (Set.range (fun j : {j // R.tag j = i} =>
      (p i).classOf X (eqToHom (congrArg P j.property.symm) ≫ R.col j))) = ⊤ := by
  apply top_unique
  intro u _
  obtain ⟨f,rfl⟩ := (p i).surj X u
  have e : ∑ j, (f ≫ R.row j) ≫ R.col j = f := by
    simp only [Category.assoc,← comp_sum,R.total,Category.comp_id]
  rw [← e,map_sum]
  apply Submodule.sum_mem
  intro j _
  by_cases h : R.tag j = i
  · subst i
    rw [Point.class_pre]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨⟨j,rfl⟩,by simp⟩
  rw [((p i).zero_iff _).mpr ((sep i _ (Ne.symm h) _).post _)]
  exact Submodule.zero_mem _

include R in
theorem finite_space (sep : Separated P) (i : T) : Module.Finite (p i).Dᵐᵒᵖ ((p i).space X) := by
  classical
  constructor
  rw [← generators_span p R sep i]
  exact Submodule.fg_span (Set.finite_range _)

theorem unsupported (sep : Separated P) (i : T) (h : i ∉ Set.range R.tag) :
    Subsingleton ((p i).space X) := by
  have : IsEmpty {j // R.tag j = i} := ⟨fun j => h ⟨j,j.property⟩⟩
  have e := generators_span p R sep i
  rw [Set.range_eq_empty,Submodule.span_empty] at e
  exact ⟨fun a b => sub_eq_zero.mp (show a - b ∈ (⊥ : Submodule (p i).Dᵐᵒᵖ ((p i).space X))
    from by rw [e]; trivial)⟩

end Incidence.Probes
