module

public import CRT.Representations.Morphisms.SignedJoin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Preorder.Finite

/-! # Independent events from separating witnesses -/

@[expose] public section
noncomputable section
namespace Incidence.Tables
open Finsupp Module
open scoped Classical
variable {S I A : Type} {k : Type} [Field k]

def weight (U : Set S) : (S →₀ k) →ₗ[k] k :=
  linearCombination k (fun s => if s ∈ U then 1 else 0)

theorem weight_send (f : S → A) (U : Set A) (m : S →₀ k) :
    weight U (send f m) = weight (f ⁻¹' U) m := by
  suffices h : (weight U).comp (send (k := k) f) = weight (f ⁻¹' U) from
    DFunLike.congr_fun h m
  apply lhom_ext
  intro x c
  simp [weight,send]

@[simp] theorem weight_empty (m : S →₀ k) : weight ∅ m = 0 := by
  simp [weight,linearCombination_apply,Finsupp.sum]

def lower [PartialOrder A] : (A →₀ k) →ₗ[k] (A → k) :=
  LinearMap.pi fun a => weight (Set.Iic a)

theorem lower_inj [PartialOrder A] : Function.Injective (lower (A := A) (k := k)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro m e
  by_contra h
  obtain ⟨a,ha,small⟩ := m.support.exists_minimal (support_nonempty_iff.mpr h)
  have z := congrFun e a
  change weight (Set.Iic a) m = 0 at z
  rw [weight,linearCombination_apply,Finsupp.sum,Finset.sum_eq_single_of_mem a ha] at z
  · exact (mem_support_iff.mp ha) (by simpa using z)
  intro b hb ne
  have n : ¬ b ≤ a := fun t => ne (le_antisymm t (small hb t))
  simp [n]

theorem lower_onto [PartialOrder A] [Finite A] :
    Function.Surjective (lower (A := A) (k := k)) := by
  let _ := Fintype.ofFinite A
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_finsupp_self,finrank_pi]) (f := lower (A := A) (k := k))).mp lower_inj

abbrev Live (E : I → Set S) := {U : Set S // U ∈ Set.range E ∧ U.Nonempty}

def Exposed (E : I → Set S) := ∀ U : Live E, ∃ x : S, ∀ V : Live E, x ∈ V.val ↔ U ≤ V

def samples (E : I → Set S) : (S →₀ k) →ₗ[k] (Live E → k) :=
  LinearMap.pi fun U => weight U.val

theorem independent [Finite S] {E : I → Set S} (h : Exposed E) :
    Function.Surjective (samples (k := k) E) := by
  intro y
  choose f hf using h
  obtain ⟨c,hc⟩ := lower_onto y
  refine ⟨send f c,funext fun U => ?_⟩
  change weight U.val (send f c) = _
  rw [weight_send,show f ⁻¹' U.val = Set.Iic U from Set.ext fun V => hf V U]
  exact congrFun hc U

def Consistent (E : I → Set S) (y : I → k) :=
  (∀ i, E i = ∅ → y i = 0) ∧ ∀ i j, E i = E j → y i = y j

theorem event_image [Finite S] {E : I → Set S} (h : Exposed E) (y : I → k) :
    (∃ m : S →₀ k, ∀ i, weight (E i) m = y i) ↔ Consistent E y := by
  constructor
  · rintro ⟨m,e⟩
    constructor
    · intro i hi
      rw [← e,hi,weight_empty]
    intro i j eq
    rw [← e,← e,eq]
  intro c
  choose r hr using fun U : Live E => U.property.1
  obtain ⟨m,hm⟩ := independent h (fun U => y (r U))
  refine ⟨m,fun i => ?_⟩
  by_cases e : E i = ∅
  · rw [e,weight_empty,c.1 i e]
  let U : Live E := ⟨E i,⟨i,rfl⟩,Set.nonempty_iff_ne_empty.mpr e⟩
  exact (congrFun hm U).trans (c.2 _ i (hr U))

theorem exposed_of_least [PartialOrder S] (E : I → Set S)
    (least : ∀ i, (E i).Nonempty → ∃ x, IsLeast (E i) x)
    (up : ∀ i, IsUpperSet (E i)) : Exposed E := by
  rintro ⟨_,⟨i,rfl⟩,hi⟩
  obtain ⟨x,hx,l⟩ := least i hi
  refine ⟨x,?_⟩
  rintro ⟨_,⟨j,rfl⟩,_⟩
  exact ⟨fun e _ a => up j (l a) e,fun e => e hx⟩

theorem least_of_meet [PartialOrder S] [Finite S] (U : Set S) (ne : U.Nonempty)
    (meet : ∀ x ∈ U, ∀ y ∈ U, ∃ z ∈ U, z ≤ x ∧ z ≤ y) : ∃ x, IsLeast U x := by
  obtain ⟨x,hx,l⟩ := U.toFinite.exists_minimal ne
  refine ⟨x,hx,fun y hy => ?_⟩
  obtain ⟨z,hz,a,b⟩ := meet x hx y hy
  exact (l hz a).trans b

end Incidence.Tables
