module

public import CRT.Algebraic.Observation.RingAtlas
public import CRT.Algebraic.Observation.StripAtlas

/-!
# Zero movement on a shrinking mesh

`shallow` telescopes a potential along parent links. Supply a bound on
one physical step, without a global covering assumption. The two meshes
then admit fixed prefixes independent of the final cutoff. The embedding
calculation for each local step is given in the mathematical guide.
-/

@[expose] public section

namespace Incidence.Access

open Finset Dirichlet
open scoped Classical

variable {X : Type}

/-- The physical scale at depth j, in units of the outer radius. -/
noncomputable def scale (j : ℕ) : ℝ := 1 / 2^j

/-- One finer level halves the length unit. -/
theorem half (j : ℕ) : scale (j+1) + scale (j+1) = scale j := by
  unfold scale
  rw [pow_succ]
  ring

private theorem ancestor (d : Gauge X) (level : X → ℕ)
    (step : ∀ x, 0 < level x → ∃ y, level x = level y+1 ∧ d.d x y ≤ scale (level x))
    (D : ℕ) (x : X) (h : D ≤ level x) :
    ∃ y, level y = D ∧ d.d x y + scale (level x) ≤ scale D := by
  generalize e : level x = n
  induction n generalizing x with
  | zero =>
    have a : D = 0 := by omega
    exact ⟨x,by omega,by rw [d.self,a,zero_add]⟩
  | succ n ih =>
    by_cases equal : D = n+1
    · exact ⟨x,by omega,by rw [d.self,equal,zero_add]⟩
    obtain ⟨z,l,near⟩ := step x (by omega)
    obtain ⟨y,b,a⟩ := ih z (by omega) (by omega)
    rw [e] at near
    exact ⟨y,b,by linarith [d.tri x z y,half n]⟩

/-- Install all shallow sites. Every deeper query is approximated at its
ancestor by a real zero-movement read. The move relation can be directed. -/
theorem shallow (d : Gauge X) (E : X → X → Prop) (level : X → ℕ)
    (step : ∀ x, 0 < level x → ∃ y, level x = level y+1 ∧ d.d x y ≤ scale (level x))
    (D : ℕ) (S : Finset X) (contains : ∀ x, level x ≤ D → x ∈ S) :
    Serves d (travel E) Set.univ S 0 1 (scale D) := by
  apply (service _ _ _ _ _ (by decide : 0 < 1) _).mpr
  intro x _
  have pos (n : ℕ) : 0 ≤ scale n := by unfold scale; positivity
  rcases le_total (level x) D with a|a
  · exact ⟨x,contains _ a,x,Walk.stay ..,by rw [d.self]; exact pos _⟩
  obtain ⟨y,h,b⟩ := ancestor d level step D x a
  exact ⟨y,contains _ h.le,y,Walk.stay ..,by linarith [pos (level x)]⟩

/-- The same dyadic prefix works at every strip cutoff, including N < D.
Only the parent displacement estimate uses the ambient geometry. -/
theorem Strip.physical {N : ℕ} (d : Gauge (Strip.Cell N)) (D : ℕ)
    (step : ∀ x y, Strip.Child y x → d.d x y ≤ scale x.level) :
    Feasible d (travel Strip.Edge) Set.univ (2*2^D-1) 0 1 (scale D) := by
  refine ⟨Strip.layers N D,by have := Strip.prefixSize N D; omega,
    shallow d _ Strip.Cell.level ?_ D _ (fun x h => Strip.member x h)⟩
  intro x hx
  obtain ⟨y,h⟩ := Strip.up x hx
  exact ⟨y,h.1,step x y h⟩

/-- The truncated list of rings contains each actual layer through D. -/
def Ring.layers (N C D : ℕ) : Finset (Ring.Cell N C) :=
  univ.image fun x : Ring.Cell D C =>
    ((⟨min x.1.val N,Nat.lt_succ_of_le (min_le_right ..)⟩ : Fin (N+1)),x.2)

/-- Four sectors can be used at every level, or any other fixed C+1.
The required local step is on one ray. -/
theorem Ring.physical {N C : ℕ} (d : Gauge (Ring.Cell N C)) (D : ℕ)
    (step : ∀ x y : Ring.Cell N C, x.2 = y.2 → x.1.val = y.1.val+1 → d.d x y ≤ scale x.1.val) :
    Feasible d (travel Ring.Edge) Set.univ ((D+1)*(C+1)) 0 1 (scale D) := by
  refine ⟨Ring.layers N C D,card_image_le.trans (by simp [Ring.Cell,Fintype.card_prod]),
    shallow d _ (fun x => x.1.val) ?_ D _ ?_⟩
  · intro x hx
    let y : Ring.Cell N C := (⟨x.1.val-1,by omega⟩,x.2)
    have a : x.1.val = y.1.val+1 := by simp [y]; omega
    exact ⟨y,a,step x y rfl a⟩
  · intro x hx
    refine mem_image.mpr ⟨(⟨x.1.val,Nat.lt_succ_of_le hx⟩,x.2),mem_univ _,Prod.ext ?_ rfl⟩
    exact Fin.ext (min_eq_left (Nat.le_of_lt_succ x.1.isLt))

end Incidence.Access
