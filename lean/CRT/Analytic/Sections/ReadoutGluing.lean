module

public import CRT.Analytic.Sections

@[expose] public section

namespace Incidence

open Set

/-- Open-cover gluing for one fixed complex-coordinate readout. Agreement is
imposed on the lifts. Readout agreement follows by restriction of the glued lift. -/
theorem holomorphic_readout_gluing {ι : Type*} {p b F : ℂ → ℂ}
    (D : ι → Set ℂ) (s : ι → ℂ → ℂ)
    (ho : ∀ i, IsOpen (D i)) (hs : ∀ i, IsHolomorphicSection p (D i) (s i))
    (agree : ∀ i j, EqOn (s i) (s j) (D i ∩ D j))
    (observe : ∀ i, EqOn (b ∘ s i) F (D i)) :
    ∃ t, IsHolomorphicSection p (⋃ i, D i) t ∧ (∀ i, EqOn t (s i) (D i)) ∧
      EqOn (b ∘ t) F (⋃ i, D i) := by
  obtain ⟨t, ht, he, _⟩ := glue_holomorphic_sections D s ho hs agree
  refine ⟨t, ht, he, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact (congrArg b (he i hi)).trans (observe i hi)

end Incidence
