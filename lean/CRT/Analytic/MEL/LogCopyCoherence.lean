module

public import CRT.Analytic.MEL.MaximalExtensions

@[expose] public section

namespace Incidence.MELMaximalExtensions

open Complex Set

/-- Two copies of the actual logarithm section have a single integral
branch difference on a connected open. Restriction retains the same
integer wherever both sections are restricted. -/
theorem log_copy_difference {U : Set ℂ} (ho : IsOpen U) (hc : IsConnected U)
    {l t : ℂ → ℂ} (hl : IsHolomorphicSection exp U l) (ht : IsHolomorphicSection exp U t) :
    ∃ n : ℤ, ∀ z ∈ U, l z - t z = n * (2 * (Real.pi : ℂ) * I) := by
  obtain ⟨x, hx⟩ := hc.nonempty
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp ((hl.2 hx).trans (ht.2 hx).symm)
  let shift : ℂ := n * (2 * (Real.pi : ℂ) * I)
  have hs : exp shift = 1 := exp_eq_one_iff.mpr ⟨n, rfl⟩
  have ht' : IsHolomorphicSection exp U (fun z => t z + shift) := by
    refine ⟨ht.1.add (differentiableOn_const _), fun z hz => ?_⟩
    change exp (t z + shift) = z
    rw [exp_add, show exp (t z) = z from ht.2 hz, hs, mul_one]
  have he := log_eqOn_of_eq ho hc hl ht' hx hn
  exact ⟨n, fun z hz => by
    change l z - t z = shift
    rw [he hz]
    change t z + shift - t z = shift
    ring⟩

theorem log_copy_coherent_iff {U : Set ℂ} (ho : IsOpen U) (hc : IsConnected U)
    {l t : ℂ → ℂ} (hl : IsHolomorphicSection exp U l) (ht : IsHolomorphicSection exp U t) :
    EqOn l t U ↔ ∃ x ∈ U, l x - t x = 0 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hc.nonempty
    exact ⟨x, hx, sub_eq_zero.mpr (h hx)⟩
  · rintro ⟨x, hx, h⟩
    exact log_eqOn_of_eq ho hc hl ht hx (sub_eq_zero.mp h)

end Incidence.MELMaximalExtensions
