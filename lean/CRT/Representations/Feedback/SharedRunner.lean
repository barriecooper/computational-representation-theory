module

public import CRT.Representations.Feedback.TemporalSplit

/-!
# When can local optima use one shared runner?

Apply `atMiddle` to `Slice.splitFramedEquiv` with inputs, outputs and outer
banks fixed. The resulting equivalence splits complete witnesses, including
hidden occurrences. A runner may permit many such witnesses or none.
Use `optimal_iff` with a common natural tariff and the exact duplicate
boundary charge. For example, a fixed instruction may need a correction
on one input but not another. Independent choices can then underprice
the run. Dynamic programming must retain the instruction as well as the bank.
-/

@[expose] public section

namespace Incidence.TimeExpansion.SharedRunner

/-- Restrict a dependent trajectory split to a prescribed intermediate state.
The inverse glues the two actual pieces using the original equivalence. -/
def atMiddle {A S : Type*} {P : S → Type*} (e : A ≃ Σ s, P s) (s : S) :
    {a // (e a).1 = s} ≃ P s where
  toFun a := a.property ▸ (e a.val).2
  invFun p := ⟨e.symm ⟨s, p⟩, by simp⟩
  left_inv := by
    rintro ⟨a, h⟩
    apply Subtype.ext
    dsimp
    subst s
    exact e.symm_apply_apply a
  right_inv := by
    intro p
    dsimp
    generalize_proofs h
    revert h
    rw [e.apply_symm_apply]
    intro h
    rfl

variable {K W L R : Type*}

/-- A price includes an attaining runner and witness. Empty fibres have no price. -/
def Minimum (ok : K → W → Prop) (cost : K → W → Nat) (n : Nat) : Prop :=
  (∃ k w, ok k w ∧ cost k w = n) ∧ ∀ k w, ok k w → n ≤ cost k w

/-- A shared runner must license both actual restrictions. No switching at the cut. -/
def Shared (e : W ≃ L × R) (a : K → L → Prop) (b : K → R → Prop)
    (k : K) (w : W) : Prop := a k (e w).1 ∧ b k (e w).2

variable (e : W ≃ L × R) {a : K → L → Prop} {b : K → R → Prop}
  {f : K → L → Nat} {g : K → R → Nat} {c : K → W → Nat}
  {x y z bank : Nat}

/-- Even before optimisation, feasibility is intersection of runner supports. -/
theorem feasible_iff :
    (∃ k w, Shared e a b k w) ↔ ∃ k l r, a k l ∧ b k r := by
  constructor
  · rintro ⟨k,w,h⟩
    exact ⟨k,_,_,h⟩
  · rintro ⟨k,l,r,h⟩
    exact ⟨k,e.symm (l,r), by simpa [Shared] using h⟩

variable (account : ∀ k w, c k w + bank = f k (e w).1 + g k (e w).2)
  (left : Minimum a f x) (right : Minimum b g y)
include account left right

/-- Restriction bounds every legal implementation, including nonoptimal ones. -/
theorem lower (k : K) (w : W) (h : Shared e a b k w) :
    x + y ≤ c k w + bank := by
  rw [account]
  exact Nat.add_le_add (left.2 _ _ h.1) (right.2 _ _ h.2)

/-- Sharpness at an attained joint minimum is equivalent to a common optimal
runner. The reverse implication needs only local certificates to build a run. -/
theorem optimal_iff (joint : Minimum (Shared e a b) c z) :
    z + bank = x + y ↔ ∃ k l r, (a k l ∧ f k l = x) ∧ (b k r ∧ g k r = y) := by
  constructor
  · intro eq
    obtain ⟨k,w,h,hz⟩ := joint.1
    have := account k w
    have hl := left.2 _ _ h.1
    have hr := right.2 _ _ h.2
    exact ⟨k, (e w).1, (e w).2, ⟨h.1, by omega⟩, h.2, by omega⟩
  · rintro ⟨k,l,r,⟨ha,hf⟩,hb,hg⟩
    have h := joint.2 k (e.symm (l,r)) (by simp [Shared, ha, hb])
    have hh := account k (e.symm (l,r))
    rw [e.apply_symm_apply] at hh
    dsimp at hh
    obtain ⟨i,w,hw,rfl⟩ := joint.1
    have := lower e account left right i w hw
    omega

/-- A checkable sufficient condition for Bellman addition. If any legal
right piece can be reimplemented under any runner at no extra price,
keep a left optimiser and transport a right optimiser to its runner. -/
theorem portable (move : ∀ i r, b i r → ∀ k, ∃ t, b k t ∧ g k t ≤ g i r) :
    ∃ z, Minimum (Shared e a b) c z ∧ z + bank = x + y := by
  obtain ⟨k,l,ha,hf⟩ := left.1
  obtain ⟨i,r,hb,hg⟩ := right.1
  obtain ⟨t,ht,le⟩ := move i r hb k
  have eq := account k (e.symm (l,t))
  rw [e.apply_symm_apply] at eq
  dsimp at eq
  have := right.2 k t ht
  refine ⟨_, ⟨⟨k,e.symm (l,t), by simp [Shared,ha,ht],rfl⟩, ?_⟩, by omega⟩
  intro j w hw
  have bound := lower e account left right j w hw
  omega

omit left right in
/-- Retain the runner at the cut. Minima conditional on the same runner
always glue optimally within that fibre. A separate record of price d
is charged once at the internal boundary. -/
theorem conditioned (k : K) (d : Nat) (l : L) (r : R)
    (hl : a k l) (hr : b k r)
    (fl : ∀ t, a k t → f k l ≤ f k t) (gr : ∀ t, b k t → g k r ≤ g k t) :
    ∃ w, Shared e a b k w ∧ c k w + bank + d = f k l + g k r + d ∧
      ∀ v, Shared e a b k v → c k w + d ≤ c k v + d := by
  refine ⟨e.symm (l,r), by simp [Shared,hl,hr], by simp [account], ?_⟩
  intro v hv
  have h := Nat.add_le_add (fl _ hv.1) (gr _ hv.2)
  rw [← account] at h
  have eq := account k (e.symm (l,r))
  simp only [Equiv.apply_symm_apply] at eq
  omega

end Incidence.TimeExpansion.SharedRunner
