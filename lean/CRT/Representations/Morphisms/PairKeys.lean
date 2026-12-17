module

public import CRT.Representations.Morphisms.BooleanChart

/-! # Interpreting irredundant keys in the original variables -/

@[expose] public section
noncomputable section
namespace Incidence.Tables
open Finsupp Module
open scoped Classical
variable {S I A : Type} {k : Type} [Field k]

variable {V J : Type}

theorem pair_key {U W : Set S} :
    (U ≠ W ∧ Reduced ({U,W} : Set (Set S)) ∧ (occurs {U,W}).Nonempty) ↔
      (∃ s, s ∈ U ∧ s ∉ W) ∧ (∃ s, s ∉ U ∧ s ∈ W) ∧ ∃ s, s ∈ U ∧ s ∈ W := by
  constructor
  · rintro ⟨ne,r,x,h⟩
    have a : ¬ U ⊆ W := fun e => ne (r U (by simp) W (by simp) e)
    have b : ¬ W ⊆ U := fun e => ne (r W (by simp) U (by simp) e).symm
    obtain ⟨y,u,w⟩ := Set.not_subset.mp b
    exact ⟨Set.not_subset.mp a,⟨y,w,u⟩,x,h U (by simp),h W (by simp)⟩
  rintro ⟨⟨x,hx,nx⟩,⟨y,ny,hy⟩,⟨z,hz,gz⟩⟩
  refine ⟨fun e => nx (e ▸ hx),?_,z,?_⟩
  · intro a ha b hb h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | rfl | exact (nx (h hx)).elim | exact (ny (h hy)).elim
  intro a ha
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with rfl|rfl <;> assumption

namespace Binary
variable (B : Binary V J) (o : B.solutions)

theorem identified (v w : V) :
    bit (B.dev o) v = bit (B.dev o) w ↔
      ∃ c : Bool, ∀ s : B.solutions, s.val v = xor c (s.val w) := by
  rw [Set.ext_iff]
  simp only [bit,Set.mem_ofPred_eq,dev]
  constructor
  · intro h
    exact ⟨xor (o.val v) (o.val w),fun s =>
      (show ∀ a b x y : Bool, (xor a x = true ↔ xor b y = true) →
        x = xor (xor a b) y by decide) _ _ _ _ (h s)⟩
  rintro ⟨c,e⟩ s
  rw [e o,e s]
  exact (show ∀ a b t : Bool, xor (xor t a) (xor t b) = true ↔ xor a b = true
    by decide) _ _ _

theorem four (p : I → V × V) (i : I) :
    let U := bit (B.dev o) (p i).1
    let W := bit (B.dev o) (p i).2
    (U ≠ W ∧ Reduced {U,W} ∧ (occurs {U,W}).Nonempty) ↔
      Function.Surjective (readPair p (B.dev o) i) := by
  dsimp only
  rw [pair_key]
  simp only [bit,Set.mem_ofPred_eq,Bool.not_eq_true]
  constructor
  · rintro ⟨⟨x,hx,nx⟩,⟨y,ny,hy⟩,⟨z,hz,gz⟩⟩ ⟨a,b⟩
    cases a <;> cases b
    · exact ⟨o,by simp [readPair,dev]⟩
    · exact ⟨y,Prod.ext ny hy⟩
    · exact ⟨x,Prod.ext hx nx⟩
    · exact ⟨z,Prod.ext hz gz⟩
  intro h
  obtain ⟨x,hx⟩ := h (true,false)
  obtain ⟨y,hy⟩ := h (false,true)
  obtain ⟨z,hz⟩ := h (true,true)
  exact ⟨⟨x,Prod.mk.inj hx⟩,⟨y,Prod.mk.inj hy⟩,z,Prod.mk.inj hz⟩

theorem unsatisfiable (p : I → V × V) (empty : IsEmpty B.solutions) (t : I → BitPair →₀ k) :
    t ∈ LinearMap.range (marginal (B.raw p)) ↔ t = 0 := by
  constructor
  · rintro ⟨m,rfl⟩
    rw [show m = 0 from Finsupp.ext fun x => (empty.false x).elim,map_zero]
  rintro rfl
  exact Submodule.zero_mem _

end Binary
end Incidence.Tables
