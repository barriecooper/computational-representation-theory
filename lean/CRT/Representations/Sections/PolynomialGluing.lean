module

public import CRT.Representations.Sections.PolynomialLocalGlobal

@[expose] public section

namespace Incidence

open Set
open scoped ENat

/-- The left executable template itself extends across the union. Equality
on the open overlap identifies the two computed polynomials. -/
theorem polynomial_within_union_of_overlap {U V : Set ℂ} {F : ℂ → ℂ} {n : ℕ}
    (ho : IsOpen (U ∩ V)) (hn : (U ∩ V).Nonempty)
    (hU : polynomialClass.Within U F n) (hV : ∃ t, polynomialClass.realizes t V F) :
    polynomialClass.Within (U ∪ V) F n := by
  obtain ⟨a, ha, hcost⟩ := hU
  obtain ⟨b, hb⟩ := hV
  cases a
  rename_i X instX a
  cases b
  rename_i Y instY b
  change EqOn a.evaluate F U at ha
  change EqOn b.evaluate F V at hb
  have eq : a.polynomial = b.polynomial :=
    polynomial_eq_of_open ho hn fun x hx => (ha hx.1).trans (hb hx.2).symm
  refine ⟨⟨X, a⟩, ?_, hcost⟩
  change EqOn a.evaluate F (U ∪ V)
  rintro x (hx | hx)
  · exact ha hx
  · exact (congrArg (fun p : Polynomial ℂ => p.eval x) eq).trans (hb hx)

theorem polynomial_intrinsic_union_of_overlap {U V : Set ℂ} {F : ℂ → ℂ} {n : ℕ}
    (ho : IsOpen (U ∩ V)) (hn : (U ∩ V).Nonempty)
    (hU : polynomialClass.intrinsic U F ≤ (n : ℕ∞))
    (hV : ∃ t, polynomialClass.realizes t V F) :
    polynomialClass.intrinsic (U ∪ V) F ≤ (n : ℕ∞) :=
  polynomialClass.intrinsic_le_iff.mpr
    (polynomial_within_union_of_overlap ho hn (polynomialClass.intrinsic_le_iff.mp hU) hV)

end Incidence
