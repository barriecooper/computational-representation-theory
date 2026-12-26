module

public import CRT.Representations.Feedback.FibreWeight

/-!
# Intersection weight certifies uniform support

The deficit below the fibre-size target counts all excess components.
Thus any maximum-weight schedule decides whether a supporting tree
exists. This is a second mathematical certificate, not a second search.
-/

@[expose] public section
namespace Incidence.ChargedRunner.Weight
open scoped Classical
variable {I T L O C : Type} [Fintype I] [Fintype T] [AddMonoid C]
  (Q : ChargedRunner T L O C) (r : I → T)

/-- Sum of endpoint intersection sizes over directed tree links. -/
noncomputable def score (e : I → I → Bool) :=
  ∑ x, ∑ y, ∑ t : T, unitOf (e x y = true ∧ t ∈ Q.orbit (r x) ∧ t ∈ Q.orbit (r y))

/-- Sum of fibre sizes minus one, truncated separately at empty fibres. -/
noncomputable def target :=
  ∑ t : T, (vertices (fun i => t ∈ Q.orbit (r i)) Set.univ - 1)

/-- Components beyond the first in each induced forest. -/
noncomputable def excess (e : I → I → Bool) :=
  ∑ t : T, (parts (fun i => t ∈ Q.orbit (r i)) Set.univ (fun x y => e x y = true) - 1)

variable {e : I → I → Bool} (s : Schedule I Set.univ (fun x y => e x y = true))
include s

/-- Exact nonnegative deficit, with empty and singleton fibres contributing zero. -/
theorem deficit : score Q r e + excess Q r e = target Q r := by
  have flip : score Q r e =
      ∑ t : T, hits (fun i => t ∈ Q.orbit (r i)) (fun x y => e x y = true) := by
    unfold score hits
    rw [Finset.sum_comm (γ := T)]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
  rw [flip,excess,target,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  let R := fun i => t ∈ Q.orbit (r i)
  have a := forest R s
  unfold parts at *
  by_cases h : ∃ i ∈ (Set.univ : Set I), R i
  · have := mt a.2.1.mp (not_not.mpr h)
    unfold R at *
    omega
  have z : vertices R Set.univ = 0 := by
    have k (i) : ¬ R i := fun u => h ⟨i,trivial,u⟩
    simp [vertices,unitOf,k]
  unfold R at *
  omega

/-- The upper bound is attained exactly on uniformly sufficient trees. -/
theorem tight : score Q r e = target Q r ↔ Q.Support r e := by
  have d := deficit Q r s
  rw [show score Q r e = target Q r ↔ excess Q r e = 0 by omega]
  constructor
  · intro h t c a i j u v
    unfold excess at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at h
    have z := Nat.sub_eq_zero_iff_le.mp (Nat.add_eq_zero_iff.mp h).1
    exact ((forest (fun x => t ∈ Q.orbit (r x)) s).2.2.mp z)
      c a i trivial j trivial u v
  intro h
  apply Finset.sum_eq_zero
  intro t _
  apply Nat.sub_eq_zero_of_le
  exact (forest (fun x => t ∈ Q.orbit (r x)) s).2.2.mpr
    (fun c a i _ j _ => h t c a i j)

/-- Any supplied maximum-weight schedule can certify existence or exclusion. -/
theorem maximum (best : ∀ f : I → I → Bool,
    Schedule I Set.univ (fun x y => f x y = true) → score Q r f ≤ score Q r e) :
    score Q r e = target Q r ↔ ∃ f : I → I → Bool,
      Schedule I Set.univ (fun x y => f x y = true) ∧ Q.Support r f := by
  constructor
  · exact fun h => ⟨e,s,(tight Q r s).mp h⟩
  rintro ⟨f,u,v⟩
  have a := best f u
  rw [(tight Q r u).mpr v] at a
  have := deficit Q r s
  omega

end Incidence.ChargedRunner.Weight
