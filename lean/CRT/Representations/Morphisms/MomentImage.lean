module

public import CRT.Representations.Morphisms.EventMoments

/-! # The signed marginal image and its rank -/

@[expose] public section
noncomputable section
namespace Incidence.Tables
open Finsupp Module
open scoped Classical
variable {S I A : Type} {k : Type} [Field k]

variable {L : I → Type} [∀ i, PartialOrder (L i)]

def marginal (r : ∀ i, S → L i) : (S →₀ k) →ₗ[k] (∀ i, L i →₀ k) :=
  LinearMap.pi fun i => send (r i)

def events (r : ∀ i, S → L i) (u : Σ i, L i) : Set S := r u.1 ⁻¹' Set.Ici u.2

def moments (t : ∀ i, L i →₀ k) (u : Σ i, L i) := weight (Set.Ici u.2) (t u.1)

theorem moments_injective : Function.Injective (moments (L := L) (k := k)) := by
  intro t u h
  funext i
  exact lower_inj (A := (L i)ᵒᵈ) (k := k) (funext fun a => congrFun h ⟨i,a⟩)

theorem marginal_moment (r : ∀ i, S → L i) (m : S →₀ k) (u : Σ i, L i) :
    moments (marginal r m) u = weight (events r u) m :=
  weight_send _ _ _

theorem marginal_image [Finite S] (r : ∀ i, S → L i) (h : Exposed (events r))
    (t : ∀ i, L i →₀ k) :
    t ∈ LinearMap.range (marginal r) ↔ Consistent (events r) (moments t) := by
  rw [← event_image h]
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨m,fun u => (marginal_moment r m u).symm⟩
  rintro ⟨m,e⟩
  exact ⟨m,moments_injective (funext fun u => (marginal_moment r m u).trans (e u))⟩

theorem marginal_kernel (r : ∀ i, S → L i) :
    LinearMap.ker (marginal (k := k) r) = LinearMap.ker (samples (events r)) := by
  apply Submodule.ext
  intro m
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro e
    funext U
    obtain ⟨i,hi⟩ := U.property.1
    change weight U.val m = 0
    rw [← hi,← marginal_moment,e]
    exact map_zero _
  intro e
  apply moments_injective
  funext i
  rw [marginal_moment]
  change _ = weight _ 0
  rw [map_zero]
  by_cases a : events r i = ∅
  · rw [a,weight_empty]
  exact congrFun e ⟨_,⟨i,rfl⟩,Set.nonempty_iff_ne_empty.mpr a⟩

theorem marginal_rank [Finite S] (r : ∀ i, S → L i) (h : Exposed (events r)) :
    finrank k (LinearMap.range (marginal (k := k) r)) = Nat.card (Live (events r)) := by
  let _ := Fintype.ofFinite (Live (events r))
  have a := (marginal (k := k) r).finrank_range_add_finrank_ker
  have b := (samples (k := k) (events r)).finrank_range_add_finrank_ker
  rw [marginal_kernel] at a
  rw [LinearMap.range_eq_top.mpr (independent h),finrank_top,finrank_pi] at b
  rw [Nat.card_eq_fintype_card]
  exact Nat.add_right_cancel (a.trans b.symm)

variable {V : Type} [Finite V] (D : Set (Set V)) (B : I → Set V)

def restrict (i : I) (s : D) : Set (B i) := Subtype.val ⁻¹' s.val

theorem closed_events (meet : ∀ x ∈ D, ∀ y ∈ D, x ∩ y ∈ D) :
    Exposed (events (restrict D B)) := by
  apply exposed_of_least
  · intro u ne
    apply least_of_meet _ ne
    intro x hx y hy
    exact ⟨⟨_,meet _ x.property _ y.property⟩,fun _ h => ⟨hx h,hy h⟩,
      Set.inter_subset_left,Set.inter_subset_right⟩
  intro u x y h hx a ha
  exact h (hx ha)

end Incidence.Tables
