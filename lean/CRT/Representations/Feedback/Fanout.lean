module

public import CRT.Representations.Feedback.Elimination

/-!
# Bounding the price of removing replicas

Use `distribution` for the local loss after owner selection. A parent
loses only newly remote consumers, excluding formerly paid reads.
`fanout` bounds this by excess degree on duplicated sites, so a uniform
excess degree D suffices as an elimination fee. A binary fork costs at
most one extra entry, and deleting a paid source can save another.
-/

@[expose] public section

namespace Incidence.Replica

open OwnerCost Finset
open scoped Classical

variable {X I : Type} {d : X → X} [Fintype X] (P : Replica d I)
  (o : X → I) (h : ∀ x, x ∈ P.active (o x))

/-- Newly remote destinations whose selected execution used to have local input. -/
noncomputable def lost := (starts d o).filter fun y => d y ≠ y ∧ d y ∈ P.active (o y)

/-- Proper children whose selected charts had a local copy of the parent. -/
noncomputable def requests (x : X) :=
  (children d x).filter fun y => x ∈ P.active (o y)

/-- Partition local demand into new deliveries and the group served by the
retained chart. With greedy selection the served group is largest. -/
theorem balance (x : X) (h : ∀ x, x ∈ P.active (o x)) :
    ((P.lost o).filter fun y => d y = x).card +
      ((children d x).filter fun y => o y = o x).card = (P.requests o x).card := by
  let a := (P.lost o).filter fun y => d y = x
  let b := (children d x).filter fun y => o y = o x
  have dis : Disjoint a b := by
    apply disjoint_left.mpr
    intro y ha hb
    obtain ⟨hl,e⟩ := mem_filter.mp ha
    obtain ⟨hs,hn,_⟩ := mem_filter.mp hl
    exact ((mem_starts ..).mp hs).resolve_left hn
      (by rw [e,(mem_filter.mp hb).2])
  have eq : a ∪ b = P.requests o x := by
    ext y
    by_cases e : d y = x
    · by_cases f : o y = o x
      · simp [a,b,lost,requests,children,mem_starts,e,f,h,ne_comm]
      · simp [a,b,lost,requests,children,mem_starts,e,Ne.symm f,f,ne_comm]
    · simp [a,b,requests,children,e]
  exact (card_union_of_disjoint dis).symm.trans (congrArg card eq)

/-- Only sites with more than one active copy can incur a loss. -/
def Multiple (x : X) := ∃ i, x ∈ P.active i ∧ P.owner x ≠ i

private theorem local_loss (g : P.Greedy o) (x : X) (h : ∀ x, x ∈ P.active (o x)) :
    ((P.lost o).filter fun y => d y = x).card ≤
      if P.Multiple x then (children d x).card - 1 else 0 := by
  by_cases pos : 0 < ((P.lost o).filter fun y => d y = x).card
  · obtain ⟨y,hy⟩ := card_pos.mp pos
    obtain ⟨hl,e⟩ := mem_filter.mp hy
    obtain ⟨hs,hn,ha⟩ := mem_filter.mp hl
    rw [e] at ha
    have ne := ((mem_starts ..).mp hs).resolve_left hn
    rw [e] at ne
    have multi : P.Multiple x := by
      by_cases z : P.owner x = o y
      · exact ⟨o x,h x,by rw [z]; exact Ne.symm ne⟩
      · exact ⟨o y,ha,z⟩
    have served := (show 0 < ((children d x).filter fun z => o z = o y).card from card_pos.mpr
      ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e,by rw [← e]; exact Ne.symm hn⟩,rfl⟩⟩).trans_le
      (g x _ ha)
    have eq := P.balance o x h
    have le : (P.requests o x).card ≤ (children d x).card := card_le_card (filter_subset ..)
    simp only [multi,↓reduceIte]
    omega
  · omega

variable [Fintype I]

/-- Thinning charges exactly the starts of the selected owner map,
without shrinking its reserved footprint. -/
theorem thin_cost (p : ℕ) : (P.thin o h).cost p = price d o := by
  exact partition_cost o P.rank P.earlier p

/-- Bound the new base by the old base plus exactly the newly remote
demands. This may overestimate if old paid entries disappear. -/
theorem distribution (h : ∀ x, x ∈ P.active (o x)) :
    price d o ≤ P.cost 0 + (P.lost o).card := by
  let s := (starts d o).filter fun y => y ∈ P.paid (o y)
  have sub : starts d o ⊆ s ∪ P.lost o := by
    intro y hy
    by_cases e : d y = y ∨ d y ∉ P.active (o y)
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,(P.billed ..).mpr ⟨h y,e⟩⟩)
    · push Not at e
      exact mem_union_right _ (mem_filter.mpr ⟨hy,e⟩)
  have le : s.card ≤ P.entries := by
    rw [show s.card = ∑ i, (s.filter fun y => o y = i).card from
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)]
    apply sum_le_sum
    intro i _
    apply card_le_card
    intro y hy
    obtain ⟨hs,rfl⟩ := mem_filter.mp hy
    exact (mem_filter.mp hs).2
  have t := (card_le_card sub).trans (card_union_le ..)
  rw [tariff,price]
  omega

/-- The excess fan-out sum only charges sites with multiple active copies. -/
theorem fanout (g : P.Greedy o) (h : ∀ x, x ∈ P.active (o x)) :
    price d o ≤ P.cost 0 + ∑ x, if P.Multiple x then (children d x).card - 1 else 0 := by
  apply le_trans (P.distribution o h)
  apply Nat.add_le_add_left
  rw [show (P.lost o).card = ∑ x, ((P.lost o).filter fun y => d y = x).card from
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)]
  exact sum_le_sum fun x _ => P.local_loss o g x h

/-- One extra copy witnesses each duplicated site. -/
theorem multiple_bound : (univ.filter P.Multiple).card ≤ P.extras := by
  let s := fun i => (P.active i).filter fun x => P.owner x ≠ i
  have sub : univ.filter P.Multiple ⊆ univ.biUnion s := by
    intro x hx
    obtain ⟨i,ha,ne⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨ha,ne⟩⟩
  exact (card_le_card sub).trans card_biUnion_le

/-- At excess degree at most D the old plan can be replaced at fee D
without increasing price, including when D is zero. -/
theorem eliminate (D : ℕ) (deg : ∀ x, (children d x).card ≤ D + 1) :
    ∃ Q : Replica d I, Q.footprint = P.footprint ∧ Q.Single ∧ Q.cost 0 ≤ P.cost D := by
  obtain ⟨f,t,g⟩ := P.select
  refine ⟨P.thin f t,rfl,P.unique f t,?_⟩
  rw [thin_cost]
  apply le_trans (P.fanout f g t)
  have le : (∑ x, if P.Multiple x then (children d x).card - 1 else 0) ≤
      ∑ x ∈ univ.filter P.Multiple, D := by
    rw [sum_filter]
    apply sum_le_sum
    intro x _
    have := deg x
    split <;> omega
  rw [sum_const] at le
  change _ ≤ (univ.filter P.Multiple).card * D at le
  rw [mul_comm] at le
  have t' := le.trans (Nat.mul_le_mul_left D P.multiple_bound)
  rw [tariff,tariff]
  omega

end Incidence.Replica
