module

public import CRT.Boolean.Quadratic.Defect

/-!
# Exact store reachability

Starting at zero, adjoin only products of currently available wires whose
classes belong to the proposed final space. Any maximal path suffices.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic

open Module Submodule
variable {V : Type} [AddCommGroup V]

/-- A fixed point for adjoining allowed products inside the candidate. -/
def ClosedIn (S T : Space V) :=
  ∀ f g : V → F, pol f ∈ T → pol g ∈ T → pol (f*g) ∈ S → pol (f*g) ∈ T

/-- No proper subspace can stop the construction. -/
def Exhausts (S : Space V) := ∀ T ≤ S, ClosedIn S T → S ≤ T

theorem Trace.contained {s b} {P S T : Space V} (t : Trace b s P)
    (sub : P ≤ S) (fixed : ClosedIn S T) : P ≤ T := by
  induction t with
  | nil => exact bot_le
  | @gate _ A _ f g hf hg _ ih =>
    have e := ih (le_trans (show A ≤ push A (f*g) from le_sup_left) sub)
    exact sup_le e ((span_singleton_le_iff_mem _ _).mpr
      (fixed f g (e hf) (e hg) (sub (mem_sup_right (subset_span (Set.mem_singleton _))))))

theorem Trace.exhausts {s b} {S : Space V} (t : Trace b s S) : Exhausts S :=
  fun _ _ fixed => t.contained le_rfl fixed

variable [Fintype V]

/-- Extend any independent chronological prefix, one actual gate at a time.
This also proves confluence of greedy choices for a reachable candidate. -/
theorem Exhausts.extend {S : Space V} (h : Exhausts S) (n : ℕ)
    (T : Space V) (sub : T ≤ S) (t : Trace false (finrank F T) T)
    (d : finrank F S ≤ finrank F T + n) : Trace false (finrank F S) S := by
  induction n generalizing T with
  | zero =>
    rwa [← Submodule.eq_of_le_of_finrank_le sub (by omega)]
  | succ n ih =>
    by_cases e : S ≤ T
    · rwa [le_antisymm e sub]
    have u : ¬ ClosedIn S T := fun k => e (h T sub k)
    unfold ClosedIn at u
    push Not at u
    obtain ⟨f,g,hf,hg,m,out⟩ := u
    have a : finrank F (push T (f*g)) = finrank F T + 1 :=
      finrank_sup_span_singleton (K := F) (V := V → V → F) (p := T) (v := pol (f*g)) out
    exact ih (push T (f*g)) (sup_le sub ((span_singleton_le_iff_mem _ _).mpr m))
      (by rw [a]; exact .gate t f g hf hg (by simp)) (by omega)

/-- Feasible final spaces have minimum exact-store cost equal to dimension. -/
theorem exhausts_iff (S : Space V) :
    Exhausts S ↔ Trace false (finrank F S) S :=
  ⟨fun h => h.extend (finrank F S) ⊥ bot_le (by simp; exact .nil) (by simp),
    Trace.exhausts⟩

/-- The criterion refers to the entire store of the indexed syntax.
In particular, a different representative of a future wire is not
given away at the beginning of a closure test. -/
theorem exhausts_code [Module F V] (S : Space V) :
    Exhausts S ↔ (∀ B ∈ S, ∃ f, pol f = B) ∧
      ∃ p : Code V false (finrank F S), Realizes p.run S := by
  constructor
  · intro h
    have t := (exhausts_iff S).mp h
    exact ⟨t.represent,t.compile⟩
  rintro ⟨actual,p,h⟩
  obtain ⟨T,t,r⟩ := p.sound
  have e : T ≤ S := by
    intro B m
    obtain ⟨f,rfl⟩ := t.represent _ m
    exact (h f).mpr ((r f).mp m)
  have a : S ≤ T := by
    intro B m
    obtain ⟨f,rfl⟩ := actual B m
    exact (r f).mpr ((h f).mp m)
  rw [le_antisymm a e]
  exact t.exhausts

/-- At-most feasibility for the requested outputs, allowing extra registers. -/
theorem closure_budget {ι : Type} (q : ι → V → F) (n : ℕ) :
    (∃ s ≤ n, Computes false q s) ↔
    ∃ S, required q ≤ S ∧ finrank F S ≤ n ∧ Exhausts S := by
  constructor
  · rintro ⟨_,b,S,t,e⟩
    exact ⟨S,e,t.bound.trans b,t.exhausts⟩
  rintro ⟨S,e,b,h⟩
  exact ⟨_,b,S,(exhausts_iff S).mp h,e⟩

end Incidence.BooleanQuadratic
