module

public import CRT.Representations.Morphisms.MomentImage
public import Mathlib.Tactic.Tauto

/-! # Majority, principal events and irredundant conjunctions -/

@[expose] public section
noncomputable section
namespace Incidence.Tables
open Finsupp Module
open scoped Classical
variable {S I A : Type} {k : Type} [Field k]

abbrev BitPair := Bool × Bool
abbrev Observation (I : Type) := Σ _ : I, BitPair

structure Median (C : Set (Set S)) : Prop where
  base : ∃ o : S, ∀ U ∈ C, o ∉ U
  vote : ∀ x y z : S, ∃ t : S, ∀ U ∈ C,
    t ∈ U ↔ (x ∈ U ∧ y ∈ U) ∨ (x ∈ U ∧ z ∈ U) ∨ (y ∈ U ∧ z ∈ U)

variable {C : Set (Set S)} (M : Median C)

def occurs (D : Set (Set S)) : Set S := {s | ∀ U ∈ D, s ∈ U}

include M in
theorem prime_event {D : Set (Set S)} (sub : D ⊆ C) (fin : D.Finite)
    (live : (occurs D).Nonempty) {U : Set S} (u : U ∈ C)
    (forces : occurs D ⊆ U) : ∃ V ∈ D, V ⊆ U := by
  obtain ⟨z,hz⟩ := live
  by_contra! n
  have build (E : Set (Set S)) (fe : E.Finite) (le : E ⊆ D) : ∃ t ∈ occurs E, t ∉ U := by
    induction E, fe using Set.Finite.induction_on with
    | empty =>
      obtain ⟨o,ho⟩ := M.base
      exact ⟨o,by simp [occurs],ho U u⟩
    | @insert V E _ _ ih =>
      have v : V ∈ D := le (Set.mem_insert _ _)
      obtain ⟨x,hx,a⟩ := Set.not_subset.mp (n V v)
      obtain ⟨y,hy,b⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) le)
      obtain ⟨t,ht⟩ := M.vote x y z
      refine ⟨t,?_,fun h => ?_⟩
      · intro W hw
        apply (ht W (sub (le hw))).mpr
        rcases hw with rfl|hw
        · exact Or.inr (Or.inl ⟨hx,hz _ v⟩)
        · exact Or.inr (Or.inr ⟨hy W hw,hz _ (le (Set.mem_insert_of_mem _ hw))⟩)
      have := (ht U u).mp h
      tauto
  obtain ⟨t,ht,e⟩ := build D fin (Set.Subset.rfl)
  exact e (forces ht)

def Reduced (D : Set (Set S)) := ∀ U ∈ D, ∀ V ∈ D, U ⊆ V → U = V

include M in
theorem reduced_le {D E : Set (Set S)} (d : D ⊆ C) (e : E ⊆ C)
    (fd : D.Finite) (fe : E.Finite) (rd : Reduced D)
    (live : (occurs D).Nonempty) (eq : occurs D = occurs E) : D ⊆ E := by
  intro U u
  obtain ⟨V,v,h⟩ := prime_event M e fe (eq ▸ live) (d u)
    (by rw [← eq]; exact fun _ h => h _ u)
  obtain ⟨W,w,g⟩ := prime_event M d fd live (e v)
    (by rw [eq]; exact fun _ a => a _ v)
  have a := rd W w U u (g.trans h)
  exact (Set.Subset.antisymm h (a ▸ g : U ⊆ V)) ▸ v

include M in
theorem median_exposed [Finite S] (D : I → Set (Set S)) (sub : ∀ i, D i ⊆ C) :
    Exposed (fun i => occurs (D i)) := by
  let profile (s : S) := {U | U ∈ C ∧ s ∈ U}
  rintro ⟨_,⟨i,rfl⟩,hi⟩
  obtain ⟨x,hx,l⟩ := (occurs (D i)).toFinite.exists_minimalFor profile _ hi
  obtain ⟨o,ho⟩ := M.base
  refine ⟨x,?_⟩
  rintro ⟨_,⟨j,rfl⟩,_⟩
  refine ⟨fun h y hy => ?_,fun h => h hx⟩
  obtain ⟨t,ht⟩ := M.vote x y o
  have a : t ∈ occurs (D i) :=
    fun U u => (ht U (sub i u)).mpr (Or.inl ⟨hx U u,hy U u⟩)
  have b : profile t ⊆ profile x := by
    rintro U ⟨u,m⟩
    exact ⟨u,by have := (ht U u).mp m; have := ho U u; tauto⟩
  have c : profile x ⊆ profile t := l a b
  intro U u
  have p := sub j u
  have := (ht U p).mp (c (show U ∈ profile x from ⟨p,h U u⟩)).2
  have := ho U p
  tauto

end Incidence.Tables
