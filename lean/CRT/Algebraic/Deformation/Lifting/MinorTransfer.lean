module

public import CRT.Algebraic.Deformation.Lifting.MinorLimit

/-!
# Testing the algebra action after restriction

A saturated block supplies a basis with exactly the local budget many
members. The original output count is arbitrary. Use the actual regular
direction for compression and the embedded basis for the graded test.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Graded
open Matrix Module
variable {t k s : ℕ} {T : Tensor (t+t) (t+t) k} {b : Fin k → ℂ}

/-- A limiting paired basis is itself approximable at the same budget. -/
theorem frame {v : Fin t → Sq (t+t)} (h : v ∈ closure (pairedFrames t)) :
    v ∈ closure (programs (t+t) t t) := by
  change v ∈ closure (pairedFrames t) at h
  apply closure_mono _ h
  rintro w ⟨⟨p⟩,_⟩
  exact (paired_slices _).mpr ⟨p.U,p.V,p.weights,p.eqn⟩

/-- Saturation replaces slice independence by an ordered algebra basis. -/
theorem saturated (hb : IsUnit (mixedContraction T b).det)
    (h : T ∈ budget true (t+t) k t) (e : Basis (Fin t) ℂ (joint (chart b T))) (q : ℕ) :
    t ≤ H (fun i => (e i).val) q := by
  apply border _ (frame ((border_iff_frame_limit T b hb e).mp h))
  exact e.linearIndependent.map' (joint (chart b T)).val.toLinearMap
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)

/-- One failed saturated corner rules out the global minimum. Membership
in the generated algebra is essential for the restriction theorem. -/
theorem corner (hb : IsUnit (mixedContraction T b).det)
    (h : T ∈ budget true (t+t) k t) {E : Sq (t+t)}
    (hm : E ∈ joint (chart b T)) (he : E * E = E) (B : Block E (s+s))
    (e : Basis (Fin s) ℂ (joint (chart b (B.restrict (chart b T))))) (q : ℕ) :
    s ≤ H (fun i => (e i).val) q := by
  have hu := chart_unit T b hb
  have hl := local_minimum (restrict_budget hb h E hm he) B b hu
  exact saturated (T := B.restrict (chart b T)) (b := b)
    (by rw [B.unit _ _ hu]; simp) hl.1 e q

end Incidence.BilinearTensor.Graded
