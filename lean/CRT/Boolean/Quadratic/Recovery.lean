module

public import CRT.Boolean.Quadratic.Bias

/-!
# Rank flags of chronological computations

A quadratic class first acquired at a gate has a small-rank representative
modulo the earlier quadratic store. Thus the quadratic part of every prefix
is generated internally by forms of rank at most twice one plus its defect.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic

open Module Submodule
variable {V : Type} [AddCommGroup V] [Fintype V] [Module F V]
variable {S : Space V} {s : ℕ} {b : Bool}

/-- A recovered direction can be adjusted by an already available
quadratic to have rank at most twice the number of high pivots plus two. -/
theorem Trace.recover_rank (t : Trace b s S) {f g u : V → F}
    (hf : pol f ∈ S) (hg : pol g ∈ S) (hu : pol u ∈ S) (k : Quad (u+f*g)) :
    ∃ r, pol r ∈ S ∧ Quad r ∧ ∃ h : Quad (u+f*g+r),
      polarRank h ≤ 2*(defect S + 1) := by
  let q := u+f*g
  obtain ⟨v,hv,e⟩ := eliminate_gate q hf hg hu
  change |walsh (q+q)| ≤ _ at e
  rw [twice] at e
  have a : |walsh (0 : V → F)| = (Fintype.card V : ℤ) := by simp [walsh,sign]
  rw [a] at e
  obtain ⟨r,hr,w,c⟩ := t.compress q v hv
  refine ⟨r,hr,w,k.add w,bias_rank _ _ ?_⟩
  rw [pow_succ', mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_left c (by decide))

/-- Internal generation at a fixed rank threshold, tested against all
subspaces containing the small-rank members. -/
def RankGenerated (A : Space V) (k : ℕ) :=
  ∀ T : Space V, (∀ q : V → F, ∀ h : Quad q, pol q ∈ A → polarRank h ≤ k → pol q ∈ T) →
    A ≤ T

/-- Uniform rank obstruction for arbitrary chronological defect. -/
theorem Trace.rank_flag (t : Trace b s S) :
    RankGenerated (core S) (2*(defect S + 1)) := by
  induction t with
  | nil => exact fun _ _ => inf_le_left.trans bot_le
  | @gate s P t f g hf hg flat ih =>
    intro T small
    have sub : P ≤ push P (f*g) := le_sup_left
    have prev : core P ≤ T := ih T (fun q h m a =>
      small q h ⟨sub m.1,m.2⟩ (a.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ
        (defect_mono sub)))))
    intro B m
    have actual := Trace.gate t f g hf hg flat
    obtain ⟨q,rfl⟩ := actual.represent B m.1
    obtain ⟨u,hu,c,rfl⟩ := (readout P (f*g) q).mp m.1
    rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) c with rfl|rfl
    · rw [zero_smul,add_zero] at m ⊢
      exact prev ⟨hu,m.2⟩
    rw [one_smul] at m ⊢
    obtain ⟨r,hr,w,h,d⟩ := t.recover_rank hf hg hu ((mem_additive _).mp m.2)
    have mr : pol r ∈ core P := ⟨hr,(mem_additive _).mpr w⟩
    have a := small _ h (by
      rw [map_add]
      exact add_mem m (show pol r ∈ core (push P (f*g)) from ⟨sub hr,mr.2⟩))
      (d.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (defect_mono sub))))
    rw [map_add] at a
    have z := T.add_mem a (prev mr)
    rwa [add_assoc, twice, add_zero] at z

/-- Above the dimension threshold, failure of rank-four generation rules
out a strict one-extra-gate advantage even when internal wedges exist. -/
theorem rank_four_obstruction {ι : Type} {q : ι → V → F} (hq : ∀ i, Quad (q i))
    (t : Computes false q s) (budget : s ≤ finrank F (required q) + 1)
    (fail : ¬ RankGenerated (required q) 4) : Computes true q s := by
  by_contra gap
  obtain ⟨S,h,e⟩ := t
  obtain ⟨d,a,_⟩ := strict_one hq h e budget gap
  have g := h.rank_flag
  rw [a,d] at g
  exact fail g

end Incidence.BooleanQuadratic
