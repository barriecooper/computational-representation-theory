module

public import CRT.Transformations.BlockPolynomialLift

@[expose] public section

namespace Incidence.PolynomialLift.Block.IndependentPairs

/-- A group of independent cyclic pairs, with its choice of retained pivot. -/
structure Group where
  pairs : ℕ
  pivot : Pivot
  deriving DecidableEq

def Group.auxiliaries (g : Group) : ℕ :=
  match g.pivot with
  | .reciprocal => 1
  | .inverse => 4 * g.pairs ^ 2

/-- Degree labels from the reviewed group calculation. The comparison below is a
certificate for these labels; identifying them with the assembled field degree is separate. -/
def Group.degreeLabel (g : Group) : ℕ :=
  match g.pivot with
  | .reciprocal => 4 * g.pairs + 1
  | .inverse => 3

def pairs (groups : List Group) : ℕ := (groups.map Group.pairs).sum
def auxiliaries (groups : List Group) : ℕ := (groups.map Group.auxiliaries).sum
def dimension (groups : List Group) : ℕ := 1 + 2 * pairs groups + auxiliaries groups
def degreeLabel (groups : List Group) : ℕ := (groups.map Group.degreeLabel).foldr max 0

private theorem coverage (groups : List Group) {h cap : ℕ} (hh : 1 ≤ h)
    (hc : cap < 4 * (h + 1) + 1) (hd : degreeLabel groups ≤ cap) :
    pairs groups ≤ h * auxiliaries groups := by
  induction groups with
  | nil => simp [pairs, auxiliaries]
  | cons g gs ih =>
    change max g.degreeLabel (degreeLabel gs) ≤ cap at hd
    have hg := (max_le_iff.mp hd).1
    have ht := ih (max_le_iff.mp hd).2
    have hgroup : g.pairs ≤ h * g.auxiliaries := by
      cases hp : g.pivot with
      | reciprocal =>
        simp [Group.degreeLabel, hp] at hg
        simp [Group.auxiliaries, hp]
        omega
      | inverse =>
        simp only [Group.auxiliaries, hp]
        have hs : g.pairs ≤ g.pairs ^ 2 := by
          cases g.pairs with
          | zero => simp
          | succ k => simp [pow_two]
        exact hs.trans (by
          calc
            g.pairs ^ 2 ≤ 4 * g.pairs ^ 2 := by omega
            _ ≤ h * (4 * g.pairs ^ 2) := by simpa using Nat.mul_le_mul_right (4 * g.pairs ^ 2) hh)
    change g.pairs + pairs gs ≤ h * (g.auxiliaries + auxiliaries gs)
    rw [Nat.mul_add]
    exact Nat.add_le_add hgroup ht

private theorem coverage_below_five (groups : List Group)
    (hne : ∀ g ∈ groups, 0 < g.pairs) (hd : degreeLabel groups < 5) :
    4 * pairs groups ≤ auxiliaries groups := by
  induction groups with
  | nil => simp [pairs, auxiliaries]
  | cons g gs ih =>
    change max g.degreeLabel (degreeLabel gs) < 5 at hd
    have hg := (max_lt_iff.mp hd).1
    have hp := hne g (by simp)
    have ht := ih (fun g hg => hne g (by simp [hg])) (max_lt_iff.mp hd).2
    have hgroup : 4 * g.pairs ≤ g.auxiliaries := by
      cases hpivot : g.pivot with
      | reciprocal =>
        simp [Group.degreeLabel, hpivot] at hg
        omega
      | inverse =>
        simp only [Group.auxiliaries, hpivot, pow_two]
        apply Nat.mul_le_mul_left
        simpa using Nat.mul_le_mul_right g.pairs hp
    change 4 * (g.pairs + pairs gs) ≤ g.auxiliaries + auxiliaries gs
    rw [Nat.mul_add]
    exact Nat.add_le_add hgroup ht

def IsNondominated (dim deg : ℕ) : Prop :=
  (∃ gs : List Group, pairs gs = 6 ∧ (∀ g ∈ gs, 0 < g.pairs) ∧
    dimension gs = dim ∧ degreeLabel gs = deg) ∧
  ∀ gs : List Group, pairs gs = 6 → (∀ g ∈ gs, 0 < g.pairs) →
    dimension gs ≤ dim → degreeLabel gs ≤ deg →
    dimension gs = dim ∧ degreeLabel gs = deg

theorem six_pair_nondominated :
    IsNondominated 19 5 ∧ IsNondominated 16 9 ∧
    IsNondominated 15 13 ∧ IsNondominated 14 25 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨List.replicate 6 ⟨1, .reciprocal⟩, by decide⟩
  · intro gs hp hne hn hd
    have hc := coverage gs (h := 1) (by decide) (by decide : 5 < _) hd
    have hstrict : ¬ degreeLabel gs < 5 := by
      intro hl
      have := coverage_below_five gs hne hl
      unfold dimension at hn
      omega
    unfold dimension at *
    omega
  · exact ⟨List.replicate 3 ⟨2, .reciprocal⟩, by decide⟩
  · intro gs hp _ hn hd
    have hc := coverage gs (h := 2) (by decide) (by decide : 9 < _) hd
    have hstrict : ¬ degreeLabel gs < 9 := by
      intro hl
      have := coverage gs (h := 1) (by decide) (by decide : 8 < _) (show _ ≤ 8 by omega)
      unfold dimension at hn
      omega
    unfold dimension at *
    omega
  · exact ⟨List.replicate 2 ⟨3, .reciprocal⟩, by decide⟩
  · intro gs hp _ hn hd
    have hc := coverage gs (h := 3) (by decide) (by decide : 13 < _) hd
    have hstrict : ¬ degreeLabel gs < 13 := by
      intro hl
      have := coverage gs (h := 2) (by decide) (by decide : 12 < _) (show _ ≤ 12 by omega)
      unfold dimension at hn
      omega
    unfold dimension at *
    omega
  · exact ⟨[⟨6, .reciprocal⟩], by decide⟩
  · intro gs hp _ hn hd
    have hc := coverage gs (h := 6) (by decide) (by decide : 25 < _) hd
    have hstrict : ¬ degreeLabel gs < 25 := by
      intro hl
      have := coverage gs (h := 5) (by decide) (by decide : 24 < _) (show _ ≤ 24 by omega)
      unfold dimension at hn
      omega
    unfold dimension at *
    omega

end Incidence.PolynomialLift.Block.IndependentPairs
