module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace Incidence
open Set Complex
open scoped ENat Topology

/-- Coordinate sections with holomorphic lifts on an open domain. -/
def IsHolomorphicSection (p : ℂ → ℂ) (U : Set ℂ) (s : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ s U ∧ EqOn (p ∘ s) id U

theorem IsHolomorphicSection.restrict {p s : ℂ → ℂ} {U V : Set ℂ}
    (h : IsHolomorphicSection p U s) (hVU : V ⊆ U) : IsHolomorphicSection p V s :=
  ⟨h.1.mono hVU, fun _ hx => h.2 (hVU hx)⟩

theorem IsHolomorphicSection.transport {p b q c h s : ℂ → ℂ} {U : Set ℂ}
    (hs : IsHolomorphicSection p U s) (hh : DifferentiableOn ℂ h (s '' U))
    (hp : q ∘ h = p) (hb : c ∘ h = b) :
    IsHolomorphicSection q U (h ∘ s) ∧ c ∘ (h ∘ s) = b ∘ s := by
  refine ⟨⟨hh.comp hs.1 (mapsTo_image _ _), ?_⟩, congrArg (fun g => g ∘ s) hb⟩
  intro x hx
  exact (congrFun hp (s x)).trans (hs.2 hx)

theorem glue_holomorphic_sections {ι : Type*} {p : ℂ → ℂ}
    (D : ι → Set ℂ) (s : ι → ℂ → ℂ)
    (ho : ∀ i, IsOpen (D i)) (hs : ∀ i, IsHolomorphicSection p (D i) (s i))
    (agree : ∀ i j, EqOn (s i) (s j) (D i ∩ D j)) :
    ∃ t, IsHolomorphicSection p (⋃ i, D i) t ∧ (∀ i, EqOn t (s i) (D i)) ∧
      ∀ u, (∀ i, EqOn u (s i) (D i)) → EqOn u t (⋃ i, D i) := by
  classical
  let t (x : ℂ) := if hx : ∃ i, x ∈ D i then s (Classical.choose hx) x else 0
  have ht (i : ι) : EqOn t (s i) (D i) := by
    intro x hx
    have he : ∃ j, x ∈ D j := ⟨i, hx⟩
    exact (dite_eq_left he).trans (agree _ _ ⟨Classical.choose_spec he, hx⟩)
  refine ⟨t, ⟨?_, ?_⟩, ht, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hn := (ho i).mem_nhds hi
    have he : t =ᶠ[𝓝 x] s i := Filter.mem_of_superset hn (ht i)
    exact (((hs i).1 x hi).differentiableAt hn |>.congr_of_eventuallyEq he).differentiableWithinAt
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (congrArg p (ht i hi)).trans ((hs i).2 hi)
  · intro u hu x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (hu i hi).trans (ht i hi).symm

theorem glue_directed_holomorphic_sections {ι : Type*} {p : ℂ → ℂ}
    (D : ι → Set ℂ) (s : ι → ℂ → ℂ)
    (ho : ∀ i, IsOpen (D i)) (hs : ∀ i, IsHolomorphicSection p (D i) (s i))
    (directed : ∀ i j, ∃ k, D i ⊆ D k ∧ D j ⊆ D k ∧
      EqOn (s i) (s k) (D i) ∧ EqOn (s j) (s k) (D j)) :
    ∃ t, IsHolomorphicSection p (⋃ i, D i) t ∧ ∀ i, EqOn t (s i) (D i) := by
  have agree (i j : ι) : EqOn (s i) (s j) (D i ∩ D j) := by
    obtain ⟨_, _, _, hi, hj⟩ := directed i j
    exact fun _ hx => (hi hx.1).trans (hj hx.2).symm
  obtain ⟨t, ht, he, _⟩ := glue_holomorphic_sections D s ho hs agree
  exact ⟨t, ht, he⟩

/-- The identity coordinate represents the identity observation globally. -/
theorem identity_section (U : Set ℂ) : IsHolomorphicSection id U id :=
  ⟨differentiableOn_id, fun _ _ => rfl⟩

end Incidence
