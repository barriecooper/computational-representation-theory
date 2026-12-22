module

public import CRT.Algebraic.Deformation.CommonSection
public import CRT.Algebraic.Deformation.EquivariantSection

/-! # Transport through paired algebra expressions and successive defects -/

@[expose] public section
noncomputable section
namespace Incidence.Extension
open LinearMap
variable {K I E Q V W : Type} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup Q] [Module K Q] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {π : E →ₗ[K] Q} {p : V →ₗ[K] W}
  {a : I → Pair K E Q} {b : I → Pair K V W}

/-- The middle and right squares determine the comparison on kernels. -/
structure Bridge (π : E →ₗ[K] Q) (a : I → Pair K E Q)
    (p : V →ₗ[K] W) (b : I → Pair K V W) where
  mid : E ≃ₗ[K] V
  base : Q ≃ₗ[K] W
  proj : ∀ x, p (mid x) = base (π x)
  top : ∀ i x, (b i).1 (mid x) = mid ((a i).1 x)
  bottom : ∀ i q, (b i).2 (base q) = base ((a i).2 q)

namespace Bridge
variable (e : Bridge π a p b)

/-- Reverse the equivalences and both intertwining squares. -/
def symm : Bridge p b π a where
  mid := e.mid.symm
  base := e.base.symm
  proj x := by apply e.base.injective; simp [← e.proj]
  top i x := by apply e.mid.injective; simp [← e.top]
  bottom i x := by apply e.base.injective; simp [← e.bottom]

/-- Transport a candidate section by the middle and base equivalences. -/
def push (s : Q →ₗ[K] E) : W →ₗ[K] V :=
  e.mid.toLinearMap.comp (s.comp e.base.symm.toLinearMap)

/-- Transport preserves the right inverse equation. -/
theorem section_push {s : Q →ₗ[K] E} (h : ∀ q, π (s q) = q) (w : W) :
    p (e.push s w) = w := by
  obtain ⟨q,rfl⟩ := e.base.surjective w
  simp [push,e.proj,h]

/-- Transport preserves intertwining for corresponding pairs. -/
theorem commutes_push {s : Q →ₗ[K] E} {x : Pair K E Q} {y : Pair K V W}
    (m : ∀ u, y.1 (e.mid u) = e.mid (x.1 u))
    (n : ∀ u, y.2 (e.base u) = e.base (x.2 u)) (c : Commutes x s) :
    Commutes y (e.push s) := by
  intro w
  obtain ⟨q,rfl⟩ := e.base.surjective w
  simp [push,n,m,c q]

include e in
/-- Transport one section for the entire family. -/
theorem common (h : Common π a) : Common p b := by
  obtain ⟨s,r,c⟩ := h
  exact ⟨e.push s,e.section_push r,fun i => e.commutes_push (e.top i) (e.bottom i) (c i)⟩

/-- Lift one common algebra expression, keeping both diagonals synchronized. -/
theorem expression (y : Pair K V W) (h : y ∈ Algebra.adjoin K (Set.range b)) :
    ∃ x ∈ Algebra.adjoin K (Set.range a),
      (∀ u, y.1 (e.mid u) = e.mid (x.1 u)) ∧
      (∀ u, y.2 (e.base u) = e.base (x.2 u)) := by
  induction h using Algebra.adjoin_induction with
  | mem _ m =>
    obtain ⟨i,rfl⟩ := m
    exact ⟨_,Algebra.subset_adjoin ⟨i,rfl⟩,e.top i,e.bottom i⟩
  | algebraMap c =>
    exact ⟨_,(Algebra.adjoin K (Set.range a)).algebraMap_mem c,
      fun u => (map_smul e.mid c u).symm,fun u => (map_smul e.base c u).symm⟩
  | add _ _ _ _ f g =>
    obtain ⟨x,hx,m,n⟩ := f
    obtain ⟨y,hy,r,s⟩ := g
    exact ⟨_,add_mem hx hy,fun u => (congrArg₂ (· + ·) (m u) (r u)).trans (map_add _ _ _).symm,
      fun u => (congrArg₂ (· + ·) (n u) (s u)).trans (map_add _ _ _).symm⟩
  | mul l _ _ _ f g =>
    obtain ⟨x,hx,m,n⟩ := f
    obtain ⟨y,hy,r,s⟩ := g
    exact ⟨_,mul_mem hx hy,fun u => (congrArg l.1 (r u)).trans (m _),
      fun u => (congrArg l.2 (s u)).trans (n _)⟩

include e in
/-- Transport individual sections for all generated expressions. -/
theorem separate (h : Separate π a) : Separate p b := by
  intro y hy
  obtain ⟨x,hx,m,n⟩ := e.expression y hy
  obtain ⟨s,r,c⟩ := h x hx
  exact ⟨e.push s,e.section_push r,e.commutes_push m n c⟩

end Bridge
end Incidence.Extension

namespace Incidence.Gluing
open Extension LinearMap
variable {I X Y H W : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup H] [Module ℂ H] [AddCommGroup W] [Module ℂ W]
  {A : X →ₗ[ℂ] Y} {D : X →ₗ[ℂ] H} {F : X →ₗ[ℂ] W}

/-- The actual successive sequence with its induced operators on all three terms. -/
def staged (f : I → Filtered A D F) :
    Extension.Sequence ℂ I (Defect (joint A D) (F.comp (ker D).subtype))
      (Defect A (D.prod F)) (Defect A D) where
  inc := (later A D F).transport
  π := (first A D F).transport
  mono := later_injective A D F
  onto := first_surjective A D F
  exactness := successive A D F
  lower i := (f i).tail.transport
  act i := ((f i).allRows.transport,(f i).initial.transport)
  left i n := ((f i).tail_map n).symm
  right i x := (f i).initial_map x

/-- A finite group action on the complex state space kills the staged obstruction. -/
theorem staged_group [Group I] [Fintype I] (f : I → Filtered A D F)
    (ρ : I →* Module.End ℂ X) (a : ∀ i, (f i).initial.state = ρ i) :
    (staged f).obstruction = 0 := by
  apply (staged f).vanishes.mpr
  obtain ⟨s,r,c⟩ := split_group ρ (by exact_mod_cast Fintype.card_ne_zero)
    (fun i => (f i).allRows) (fun i => (f i).initial) (fun i => (f i).same.trans (a i)) a
  exact ⟨s,r,fun i q => (c i q).symm⟩

end Incidence.Gluing
