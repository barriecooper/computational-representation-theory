module

public import CRT.Representations.Morphisms.BinaryEvents

/-! # Comparing only live irredundant moments -/

@[expose] public section
noncomputable section
namespace Incidence.Tables
open Finsupp Module
open scoped Classical
variable {S I A : Type} {k : Type} [Field k]

variable {L : I → Type} [∀ i, PartialOrder (L i)]
  {r : ∀ i, S → L i} {C : Set (Set S)} {D : (Σ i, L i) → Set (Set S)}

structure Chart (r : ∀ i, S → L i) (C : Set (Set S))
    (D : (Σ i, L i) → Set (Set S)) : Prop where
  median : Median C
  sub : ∀ u, D u ⊆ C
  event : ∀ u, events r u = occurs (D u)
  drop : ∀ i a E, E ⊆ D ⟨i,a⟩ → ∃ b, D ⟨i,b⟩ = E

def SupportedRows (r : ∀ i, S → L i) (t : ∀ i, L i →₀ k) :=
  ∀ i a, t i a ≠ 0 → a ∈ Set.range (r i)

def Matches (D : (Σ i, L i) → Set (Set S)) (t : ∀ i, L i →₀ k) :=
  ∀ u v, Reduced (D u) → (occurs (D u)).Nonempty → D u = D v →
    moments t u = moments t v

theorem weight_congr (m : A →₀ k) {U V : Set A}
    (e : ∀ x, m x ≠ 0 → (x ∈ U ↔ x ∈ V)) : weight U m = weight V m := by
  simp only [weight,linearCombination_apply,Finsupp.sum]
  apply Finset.sum_congr rfl
  intro x hx
  simp [e x (mem_support_iff.mp hx)]

omit [∀ i, PartialOrder (L i)] in
theorem local_eq {t : ∀ i, L i →₀ k} (h : SupportedRows r t)
    (i : I) (U V : Set (L i)) (eq : r i ⁻¹' U = r i ⁻¹' V) :
    weight U (t i) = weight V (t i) := by
  apply weight_congr
  intro a ne
  obtain ⟨x,rfl⟩ := h i a ne
  exact Set.ext_iff.mp eq x

variable [Finite S] (H : Chart r C D)
include H

theorem Chart.exposed : Exposed (events r) := by
  rw [show events r = fun u => occurs (D u) from funext H.event]
  exact median_exposed H.median D H.sub

theorem Chart.reduce (i : I) (a : L i) :
    ∃ b, Reduced (D ⟨i,b⟩) ∧ events r ⟨i,b⟩ = events r ⟨i,a⟩ := by
  let F := D ⟨i,a⟩
  let E := {U | Minimal (· ∈ F) U}
  obtain ⟨b,hb⟩ := H.drop i a E (fun _ h => h.1)
  refine ⟨b,?_⟩
  rw [H.event,H.event,hb]
  refine ⟨fun _ u _ v h => Set.Subset.antisymm h (v.2 u.1 h),?_⟩
  ext s
  constructor
  · intro h U u
    obtain ⟨V,g,v⟩ := Set.Finite.exists_le_maximal (α := (Set S)ᵒᵈ) (s := F) (Set.toFinite _) (a := U) u
    have gv : OrderDual.ofDual V ⊆ U := g
    exact gv (h _ v)
  exact fun h U u => h U u.1

theorem Chart.image (t : ∀ i, L i →₀ k) :
    t ∈ LinearMap.range (marginal r) ↔ SupportedRows r t ∧ Matches D t := by
  constructor
  · rintro ⟨m,rfl⟩
    refine ⟨fun i a h => supported (r i) m a h,?_⟩
    intro u v _ _ e
    rw [marginal_moment,marginal_moment,H.event,H.event,e]
  rintro ⟨s,c⟩
  rw [marginal_image r H.exposed]
  constructor
  · rintro ⟨i,a⟩ e
    exact (local_eq s i (Set.Ici a) ∅ e).trans (weight_empty _)
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  obtain ⟨x,rx,hx⟩ := H.reduce i a
  obtain ⟨y,ry,hy⟩ := H.reduce j b
  have eq := hx.trans (e.trans hy.symm)
  refine (local_eq s i _ _ hx).symm.trans (Eq.trans ?_ (local_eq s j _ _ hy))
  by_cases n : (events r ⟨i,x⟩).Nonempty
  · rw [H.event] at n
    rw [H.event,H.event] at eq
    apply c ⟨i,x⟩ ⟨j,y⟩ rx n
    exact Set.Subset.antisymm
      (reduced_le H.median (H.sub _) (H.sub _) (Set.toFinite _) (Set.toFinite _) rx n eq)
      (reduced_le H.median (H.sub _) (H.sub _) (Set.toFinite _) (Set.toFinite _) ry
        (eq ▸ n) eq.symm)
  have z := Set.not_nonempty_iff_eq_empty.mp n
  exact ((local_eq s i _ ∅ z).trans (weight_empty _)).trans
    ((local_eq s j _ ∅ (eq.symm.trans z)).trans (weight_empty _)).symm

omit H in
abbrev Keys (D : (Σ i, L i) → Set (Set S)) :=
  {E // E ∈ Set.range D ∧ Reduced E ∧ (occurs E).Nonempty}

theorem Chart.rank : finrank k (LinearMap.range (marginal (k := k) r)) =
    Nat.card (Keys D) := by
  rw [marginal_rank r H.exposed]
  let f : Keys D → Live (events r) := fun E =>
    ⟨occurs E.val,by
      obtain ⟨u,e⟩ := E.property.1
      exact ⟨u,(H.event u).trans (congrArg occurs e)⟩,E.property.2.2⟩
  have sub (E : Keys D) : E.val ⊆ C := by
    obtain ⟨u,e⟩ := E.property.1
    rw [← e]
    exact H.sub u
  symm
  apply Nat.card_congr (Equiv.ofBijective f _)
  constructor
  · intro E G e
    have a : occurs E.val = occurs G.val := congrArg Subtype.val e
    exact Subtype.ext (Set.Subset.antisymm
      (reduced_le H.median (sub E) (sub G) (Set.toFinite _) (Set.toFinite _)
        E.property.2.1 E.property.2.2 a)
      (reduced_le H.median (sub G) (sub E) (Set.toFinite _) (Set.toFinite _)
        G.property.2.1 G.property.2.2 a.symm))
  · rintro ⟨_,⟨⟨i,a⟩,rfl⟩,ne⟩
    obtain ⟨b,red,e⟩ := H.reduce i a
    rw [H.event] at e
    exact ⟨⟨_,⟨⟨i,b⟩,rfl⟩,red,e.symm ▸ ne⟩,Subtype.ext e⟩

end Incidence.Tables
