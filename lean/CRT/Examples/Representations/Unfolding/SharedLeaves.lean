module

public import CRT.Examples.Representations.Unfolding.TowerReplay
import Mathlib.Tactic.FinCases

/-! # The intermediate policy with all input paths identified -/

@[expose] public section

namespace Incidence.NestedSquare
open RootedPorts RootedPorts.Replay

def middle : RootedPorts (Fin 5) where
  arity i := if i = 4 then 0 else 2
  operand i j := if i = 1 then if j.val = 0 then 2 else 3 else 4
  outputCount := 2
  output j := j.castLE (by decide)

def compress : expanded.Substitution middle where
  vertex v := ⟨min v.val 4,by omega⟩
  arity := by decide
  operand := by decide
  count := rfl
  output := by decide

def storePath (v : Fin 5) := tower.leafMap.vertex (decode (v.castLE (by decide)))

theorem factor (v : Fin 10) : storePath (compress.vertex v) = tower.leafMap.vertex (decode v) := by
  fin_cases v <;> rfl

def middleMap : middle.Substitution tower.sharedPorts where
  vertex := storePath
  arity v := by fin_cases v <;> rfl
  operand v i := by
    have lift : Function.Surjective compress.vertex := by
      exact fun j => ⟨j.castLE (by decide),by fin_cases j <;> rfl⟩
    obtain ⟨w,rfl⟩ := lift v
    obtain ⟨j,rfl⟩ := (finCongr (compress.arity w)).surjective i
    let F := tower.leafMap.toSubstitution.comp numbering
    have e : ∀ w, storePath (compress.vertex w) = F.vertex w := factor
    have move {a b : Σ v, tower.UnfoldCopy v} (h : a = b)
        (i : Fin (tower.sharedPorts.arity a)) (j : Fin (tower.sharedPorts.arity b))
        (eq : i.val = j.val) : tower.sharedPorts.operand a i = tower.sharedPorts.operand b j := by
      subst b
      rw [Fin.ext eq]
    refine (move (e w) _ (Fin.cast (F.arity w) j) rfl).trans ?_
    rw [F.operand]
    change _ = storePath (middle.operand _ (Fin.cast (compress.arity w) j))
    rw [compress.operand,e]
  count := rfl
  output j := by change Fin 2 at j; fin_cases j <;> rfl

def gateTag (x : Σ v, tower.UnfoldCopy v) : ℕ :=
  if h : (tower.node x.1).isGate = true then
    tag (tower.gateCopyEquiv ⟨x.1,h⟩ x.2) else 4

theorem middle_bijective : Function.Bijective middleMap.vertex := by
  constructor
  · have inv (v : Fin 5) : gateTag (middleMap.vertex v) = v.val := by
      fin_cases v <;> rfl
    intro i j h
    exact Fin.ext ((inv i).symm.trans ((congrArg gateTag h).trans (inv j)))
  intro y
  obtain ⟨x,rfl⟩ := tower.shareLeaves_surjective.1 PUnit.unit y
  obtain ⟨i,rfl⟩ := bijective.2 x
  exact ⟨_,factor i⟩

def cheap : Plan (Fin 5) := [(4,{4}),(2,{4,2}),(3,{2,3}),(1,{1}),(4,{1,4}),(0,{0,1})]
def quick : Plan (Fin 5) := [(4,{4}),(2,{4,2}),(3,{4,2,3}),(1,{1,4}),(0,{0,1})]

abbrev State := Finset (Fin 5)

def miss (a : State) (i : Fin 5) := if i ∈ a then 0 else 1

/-- A three-slot outer multiplication must start from exactly {2,3}. -/
def debt (a : State) :=
  if 1 ∈ a then if 0 ∈ a then 0 else 1 + miss a 4
  else 3 + miss a 2 + miss a 3 + if 2 ∈ a ∧ 3 ∈ a then 0 else miss a 4

theorem step (a c : State) (v : Fin 5) (ok : allowed middle Finset.univ a v c = true)
    (bound : a.card+1 ≤ 3) : debt a ≤ debt c + 1 := by
  obtain ⟨_,fresh,inputs,sub,_⟩ := of_decide_eq_true ok
  have anti {a c : State} (h : c ⊆ a) : debt a ≤ debt c := by
    have m (i) : miss a i ≤ miss c i := by unfold miss; have := @h i; grind
    have h0 := @h 0
    have h1 := @h 1
    have h2 := @h 2
    have h3 := @h 3
    have := m 2
    have := m 3
    have := m 4
    have : miss a 4 ≤ 1 := by unfold miss; grind
    unfold debt
    grind
  apply le_trans _ (Nat.add_le_add_right (anti sub) 1)
  match v with
  | 1 =>
    have e : 2 ∈ a := inputs (0 : Fin 2)
    have f : 3 ∈ a := inputs (1 : Fin 2)
    have eq : ({2,3} : State) = a := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        simp at hi
        rcases hi with rfl|rfl <;> assumption
      rw [show ({2,3} : State).card = 2 by decide]
      omega
    rw [← eq]
    decide
  | 0 | 2 | 3 =>
    have e : 4 ∈ a := inputs (0 : Fin 2)
    simp [debt,miss,e,fresh]; grind
  | 4 => simp [debt,miss,fresh]; grind

theorem tight_lower (u : Plan (Fin 5)) (a : State)
    (h : valid middle Finset.univ a u {0,1} = true) (bound : high a u ≤ 3) :
    debt a ≤ u.length := by
  induction u generalizing a with
  | nil =>
    simp [valid] at h
    subst a
    decide
  | cons x xs ih =>
    obtain ⟨v,c⟩ := x
    rw [valid,Bool.and_eq_true] at h
    rw [high,max_le_iff] at bound
    exact (step a c v h.1 bound.1).trans (Nat.add_le_add_right (ih c h.2 bound.2) 1)

theorem middle_needed (d : State) (h : middle.Closed d) : d = Finset.univ := by
  have a : 0 ∈ d := h.1 (0 : Fin 2)
  have b : 1 ∈ d := h.1 (1 : Fin 2)
  have c : 2 ∈ d := h.2 _ b (0 : Fin 2)
  have e : 3 ∈ d := h.2 _ b (1 : Fin 2)
  have f : 4 ∈ d := h.2 _ a (0 : Fin 2)
  exact Finset.eq_univ_of_forall (by intro v; fin_cases v <;> assumption)

theorem middle_frontier (b n : ℕ) :
    (∃ u, Feasible middle Finset.univ b (Finset.univ.image middle.output) u ∧ u.length ≤ n) ↔
      (3 ≤ b ∧ 6 ≤ n) ∨ (4 ≤ b ∧ 5 ≤ n) := by
  constructor
  · rintro ⟨u,⟨h,k⟩,l⟩
    have fan := (first_use h (v := 1) (by decide) (by decide) {2,3} (by decide)).1
    rw [show ({2,3} : State).card = 2 by decide] at fan
    by_cases e : high ∅ u ≤ 3
    · rw [show Finset.univ.image middle.output = {0,1} by decide] at h
      have r := tight_lower u ∅ h e
      rw [show debt ∅ = 6 by decide] at r
      omega
    have w := work_lower (separate h le_rfl) middle_needed
    rw [Fintype.card_fin] at w
    omega
  rintro (⟨k,l⟩|⟨k,l⟩)
  · exact ⟨cheap,⟨by decide,le_trans (by decide : high ∅ cheap ≤ 3) k⟩,l⟩
  exact ⟨quick,⟨by decide,le_trans (by decide : high ∅ quick ≤ 4) k⟩,l⟩

end Incidence.NestedSquare
