module

public import CRT.Representations.Feedback.SharedRunner

/-!
# Safe pruning by continuation cost

At one visible bank let P index prefix witnesses, Q suffix requests
(including required observations), and W possible completions.
Use `bounded` to compare two prefixes and `prune` to keep a covering set.
For example, a saving of three pays for copying any suffix with at most
three extra instructions. The existential comparison need not preserve
the old occurrence history or supply an executable translator.
-/

@[expose] public section

namespace Incidence.TimeExpansion.Replacement

/-- An attained cost. With no legal witness there is no optimum. -/
def Best {W : Type*} (ok : W → Prop) (cost : W → Nat) (n : Nat) : Prop :=
  (∃ w, ok w ∧ cost w = n) ∧ ∀ w, ok w → n ≤ cost w

/-- Well ordering suffices even if infinitely many witnesses share a price. -/
theorem attain {W : Type*} {ok : W → Prop} (cost : W → Nat) (h : ∃ w, ok w) :
    ∃ n, Best ok cost n := by
  classical
  have ex : ∃ n, ∃ w, ok w ∧ cost w = n := by
    obtain ⟨w,hw⟩ := h
    exact ⟨_,w,hw,rfl⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, fun w hw => Nat.find_min' ex ⟨w,hw,rfl⟩⟩

variable {P Q W : Type*} (ok : P → Q → W → Prop) (cost : P → Q → W → Nat)

/-- Every completion of y can be replaced at x for the very same request. -/
def Covers (x y : P) : Prop :=
  ∀ q w, ok y q w → ∃ v, ok x q v ∧ cost x q v ≤ cost y q w

/-- Infeasible requests impose no obligation. Each feasible old request
requires a new attaining witness, even when its price is zero. -/
theorem values (x y : P) : Covers ok cost x y ↔
    ∀ q n, Best (ok y q) (cost y q) n →
      ∃ m, Best (ok x q) (cost x q) m ∧ m ≤ n := by
  constructor
  · intro h q n hn
    obtain ⟨w,hw,rfl⟩ := hn.1
    obtain ⟨v,hv,le⟩ := h q w hw
    obtain ⟨m,hm⟩ := attain (ok := ok x q) (cost x q) ⟨v,hv⟩
    exact ⟨m,hm,(hm.2 v hv).trans le⟩
  · intro h q w hw
    obtain ⟨n,hn⟩ := attain (ok := ok y q) (cost y q) ⟨w,hw⟩
    obtain ⟨m,hm,le⟩ := h q n hn
    obtain ⟨v,hv,rfl⟩ := hm.1
    exact ⟨v,hv,le.trans (hn.2 w hw)⟩

/-- Simulation composes when the request (including any further boundary
conditions) is preserved at both steps. -/
theorem trans {x y z : P} (h : Covers ok cost x y) (g : Covers ok cost y z) :
    Covers ok cost x z := by
  intro q w hw
  obtain ⟨v,hv,a⟩ := g q w hw
  obtain ⟨u,hu,b⟩ := h q v hv
  exact ⟨u,hu,b.trans a⟩

/-- Prefix savings pay a uniform transfer bound. Charge the shared bank
only in the prefix and the change of runner in the suffix. -/
theorem bounded (prefixCost : P → Nat) (tailCost : P → Q → W → Nat)
    (account : ∀ p q w, ok p q w → cost p q w = prefixCost p + tailCost p q w)
    (x y : P) (d : Nat) (save : prefixCost x + d ≤ prefixCost y)
    (move : ∀ q w, ok y q w → ∃ v, ok x q v ∧ tailCost x q v ≤ tailCost y q w + d) :
    Covers ok cost x y := by
  intro q w hw
  obtain ⟨v,hv,h⟩ := move q w hw
  refine ⟨v,hv,?_⟩
  rw [account _ _ _ hv, account _ _ _ hw]
  omega

/-- Retain a representative for *each* original prefix, including ties.
The forward direction reconstructs a legal optimum among the survivors.
The reverse direction rules out a newly optimal higher price. -/
theorem prune (keep : P → Prop)
    (cover : ∀ p, ∃ r, keep r ∧ Covers ok cost r p) (q : Q) (n : Nat) :
    Best (fun v : P × W => ok v.1 q v.2) (fun v => cost v.1 q v.2) n ↔
    Best (fun v : P × W => keep v.1 ∧ ok v.1 q v.2) (fun v => cost v.1 q v.2) n := by
  constructor
  · rintro ⟨⟨⟨p,w⟩,hw,rfl⟩,lo⟩
    obtain ⟨r,hr,h⟩ := cover p
    obtain ⟨v,hv,le⟩ := h q w hw
    exact ⟨⟨(r,v),⟨hr,hv⟩,le.antisymm (lo (r,v) hv)⟩, fun t ht => lo t ht.2⟩
  · rintro ⟨⟨t,ht,rfl⟩,lo⟩
    refine ⟨⟨t,ht.2,rfl⟩, ?_⟩
    rintro ⟨p,w⟩ hw
    obtain ⟨r,hr,h⟩ := cover p
    obtain ⟨v,hv,le⟩ := h q w hw
    exact (lo (r,v) ⟨hr,hv⟩).trans le

end Incidence.TimeExpansion.Replacement
