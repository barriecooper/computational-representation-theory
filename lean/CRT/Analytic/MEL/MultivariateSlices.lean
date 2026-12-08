module

public import CRT.Analytic.MEL.MultivariateIndependence
public import CRT.Analytic.MEL.HolomorphicExtension

@[expose] public section

namespace Incidence.MELMultivariate

open Set Complex

/-- Coordinates in S must be nonzero; all other coordinates are unrestricted. -/
def coordinateDomain (S : Finset (Fin r)) : Set (MELCoordinates r) :=
  {x | ∀ j ∈ S, x j ≠ 0}

theorem differentiable_slice (x : MELCoordinates r) (i : Fin r) :
    Differentiable ℂ (fun t : ℂ => Function.update x i t) := by
  apply differentiable_pi.mpr
  intro j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h]

theorem mem_domain_update {S : Finset (Fin r)} {i : Fin r} {x : MELCoordinates r}
    (hx : x ∈ coordinateDomain (S.erase i)) {t : ℂ} (ht : t ≠ 0) :
    Function.update x i t ∈ coordinateDomain S := by
  intro j hj
  by_cases h : j = i
  · subst j
    simpa using ht
  · simpa only [Function.update_of_ne h] using hx j (Finset.mem_erase.mpr ⟨h, hj⟩)

theorem slice_extension {S : Finset (Fin r)} {i : Fin r} {G L : MELCoordinates r → ℂ}
    (hG : Differentiable ℂ G) (hL : DifferentiableOn ℂ L (coordinateDomain S))
    (he : EqOn (exp ∘ L) G (coordinateDomain S)) {x : MELCoordinates r}
    (hx : x ∈ coordinateDomain (S.erase i)) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧
      EqOn H (fun t => L (Function.update x i t)) punctured ∧
      exp ∘ H = fun t => G (Function.update x i t) :=
  extend_punctured_log (hG.comp (differentiable_slice x i))
    (hL.comp (differentiable_slice x i).differentiableOn (fun _ ht => mem_domain_update hx ht))
    (fun _ ht => he (mem_domain_update hx ht))

/-- At the next coordinate-filling step, the operand is nonzero on the larger
domain. This statement uses the supplied branch on the smaller product domain. -/
theorem operand_nonzero_after_erase {S : Finset (Fin r)} {i : Fin r}
    {G L : MELCoordinates r → ℂ} (hG : Differentiable ℂ G)
    (hL : DifferentiableOn ℂ L (coordinateDomain S))
    (he : EqOn (Complex.exp ∘ L) G (coordinateDomain S))
    {x : MELCoordinates r} (hx : x ∈ coordinateDomain (S.erase i)) :
    G x ≠ 0 := by
  obtain ⟨H, _, _, hH⟩ := slice_extension hG hL he hx
  have eq : Complex.exp (H (x i)) = G x := by
    simpa only [Function.comp_apply, Function.update_eq_self] using congrFun hH (x i)
  exact eq ▸ Complex.exp_ne_zero _

theorem operand_nonzero_on_last_slice {i : Fin r} {G L : MELCoordinates r → ℂ}
    (hG : Differentiable ℂ G)
    (hL : DifferentiableOn ℂ L (coordinateDomain {i}))
    (he : EqOn (Complex.exp ∘ L) G (coordinateDomain {i})) :
    ∀ x, G x ≠ 0 := by
  intro x
  apply operand_nonzero_after_erase (i := i) hG hL he
  simp [coordinateDomain]

/-- Each coordinate has a winding obstruction on the full torus. -/
theorem no_coordinate_log (i : Fin r) {L : MELCoordinates r → ℂ}
    (hL : DifferentiableOn ℂ L (coordinateDomain Finset.univ)) :
    ¬ EqOn (Complex.exp ∘ L) (fun x => x i) (coordinateDomain Finset.univ) := by
  intro he
  let x : MELCoordinates r := Function.update 1 i 0
  have hx : x ∈ coordinateDomain (Finset.univ.erase i) := by
    intro j hj
    simp [x, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hn := operand_nonzero_after_erase (i := i) (differentiable_apply i) hL he hx
  exact hn (by simp [x])

#print axioms operand_nonzero_after_erase

end Incidence.MELMultivariate
