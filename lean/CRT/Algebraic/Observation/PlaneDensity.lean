module

public import CRT.Algebraic.Observation.TripleOffers
public import CRT.Algebraic.Observation.DensityCover

/-!
# The two-row guarantee on the plane

Use the small stack for arbitrary labelled orbit offers. Every singleton
lands in one dual plane and doubling rank preserves density comparisons.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three.Design
open Module Batches Spectrum Representation
variable {I : Type} (v : I → Plane)

/-- The multiplicity map for a single priced offer. -/
def restriction (i : I) : IntertwiningMap standard action →ₗ[ℂ] Dual ℂ Plane :=
  (LinearMap.proj i).comp (stack standard action (fun j => probe (v j)))

/-- Exact change of units for every subset of the catalogue. -/
theorem doubled (s : Finset I) :
    rank (offer v) s = 2 * rank (restriction v) s := by
  have h := (read (offer v) s).finrank_range_add_finrank_ker
  rw [read_offer,loss,dims.2] at h
  have e : read (restriction v) s = stack standard action (fun j : s => probe (v j.val)) := rfl
  have a := (read (restriction v) s).finrank_range_add_finrank_ker
  have m : finrank ℂ (IntertwiningMap standard action) = 3 :=
    congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) copies
  rw [e,m] at a
  unfold rank
  rw [read_offer,e]
  omega

/-- Independent availability and additive prices give the classical
two-row bound, even with duplicate labels and mixed orbit sizes. -/
theorem density_bound [DecidableEq I] (p : I → ℕ) (pool : Finset I) (l : List I)
    (allowed : ∀ i ∈ l, i ∈ pool)
    (full : rank (offer v) l.toFinset = rank (offer v) pool)
    {c : ℕ} (run : Scan (restriction v) p pool ∅ c) :
    2*c ≤ 3*(l.map p).sum := by
  apply three_halves _ _ pool l _ allowed _ run
  · intro i _
    have a := (read (restriction v) {i}).range.finrank_le
    simpa [rank,finrank_pi_fintype,dims.1] using a
  rw [doubled,doubled] at full
  omega

end Incidence.Three.Design
