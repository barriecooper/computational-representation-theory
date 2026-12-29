module

public import CRT.Algebraic.Observation.PlaneMargin
public import CRT.Algebraic.Observation.PolarSurvey
public import CRT.Algebraic.Observation.TurnedGuard

/-!
# A decision at positive response and measurement tolerances

On four wires per port require four retained directions and universal
safety. `measuredPass` and `measuredFail` use identical errors and
the same degree promise. `buy` and `reject` apply before acquisition.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Monitor.Decision
open ProjectiveProductPrograms
variable {k : ℕ} {p : TupleProgram (4+4) k Unit} {W : Table 4}
  {y : (Fin (4+4) → ℂ) → Fin 9 → ℂ}

/-- Keep the physical labels of both monitors. -/
abbrev J := quarter 2

/-- A design with two slots works against arbitrary subsequent table errors. -/
theorem buy :
    ∃ p : TupleProgram (4+4) 2 Unit, polar 4 p = block 1 J 1 ∧
      ∀ W, Near (polar 4 p) W (1/8) → Contract W J 4 5 1 (1/2) 3 :=
  turnedProgram (quarterRotation 2) (by norm_num) (by decide) (by norm_num) (by norm_num)

/-- Even pure-block redesign at any budget cannot rescue the fixed table. -/
theorem reject {A D : Sq 4} (sa : A.IsSymm) (sd : D.IsSymm)
    (e : Near (block A 1 D) W (1/8)) : ¬ Contract W J 4 5 1 (1/2) 3 := by
  intro h
  have d := margin (quarterRotation 2) sa sd (by norm_num) (by norm_num)
    (by decide) (h.1.shift e)
  norm_num at d

/-- An unknown program through three products needs at most nine phases. -/
theorem resolution (d : k ≤ 3) (raw : Raw p y (1/512)) :
    Near (estimate 4 y) (polar 4 p) (1/16) := by
  have h := surveyError (by decide : 2 < 9)
    (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) d) (by decide))
    (by norm_num) raw
  norm_num at h
  exact h

/-- The observed table lies close enough to the signed design. This
tests every near-silent direction of the true program. -/
theorem measuredPass (d : k ≤ 3) (raw : Raw p y (1/512))
    (obs : Near (block 1 J 1) (estimate 4 y) (1/16)) :
    Contract (polar 4 p) J 4 5 1 (1/2) 3 :=
  turnedGuard (quarterRotation 2) (by norm_num) (obs.chain (resolution d raw))
    (by norm_num) (by norm_num)

/-- Any symmetric pure blocks are allowed as a reference for rejection.
No rank promise is required of this reference or of the estimate. -/
theorem measuredFail (d : k ≤ 3) (raw : Raw p y (1/512))
    {A D : Sq 4} (sa : A.IsSymm) (sd : D.IsSymm)
    (obs : Near (block A 1 D) (estimate 4 y) (1/16)) :
    ¬ Contract (polar 4 p) J 4 5 1 (1/2) 3 := by
  have h := obs.chain (resolution d raw)
  norm_num at h
  exact reject sa sd h

end Incidence.Pure.Monitor.Decision
