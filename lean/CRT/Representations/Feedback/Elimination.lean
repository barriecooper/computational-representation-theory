module

public import CRT.Representations.Feedback.Replica

/-!
# Eliminating replicated computation on dependency paths

Use `select` to choose owners backwards by rank. At each site retain an
active chart serving the largest group of already assigned consumers.
`thin` keeps the reserved footprint, even for idle labels. For a chain
this avoids every new delivery. `assemble` transports complete matching
assignments, including exposed input ports and hidden gate tags.
-/

@[expose] public section

namespace Incidence.Replica

open OwnerCost Finset
open scoped Classical

variable {X I W : Type} {d : X → X} (P : Replica d I)

/-- Single execution at every demanded site. -/
def Single : Prop := ∀ i x, x ∈ P.active i → P.owner x = i

/-- Only proper consumers count. A self-source can also feed a child. -/
def LinearReads (d : X → X) : Prop :=
  ∀ y z, d y ≠ y → d z ≠ z → d y = d z → y = z

variable [Fintype X]

/-- Proper consumers of a site. -/
noncomputable def children (d : X → X) (x : X) := univ.filter fun y => d y = x ∧ y ≠ x

/-- Choose an active label maximising the number of children it will serve.
No global optimality is asserted for this local rule. -/
def Greedy (o : X → I) : Prop :=
  ∀ x i, x ∈ P.active i →
    ((children d x).filter fun y => o y = i).card ≤
    ((children d x).filter fun y => o y = o x).card

variable [Fintype I]

private theorem stage (N : ℕ) (bound : ∀ x, P.rank x < N) (a : ℕ) :
    ∃ o : X → I, (∀ x, x ∈ P.active (o x)) ∧
      ∀ x, N ≤ P.rank x + a → ∀ i, x ∈ P.active i →
        ((children d x).filter fun y => o y = i).card ≤
        ((children d x).filter fun y => o y = o x).card := by
  induction a with
  | zero =>
    refine ⟨P.owner,P.runs,fun x h => ?_⟩
    have := bound x
    omega
  | succ a ih =>
    obtain ⟨o,ho,g⟩ := ih
    have pick (x : X) := exists_max_image (univ.filter fun i => x ∈ P.active i)
      (fun i => ((children d x).filter fun y => o y = i).card)
      ⟨o x,mem_filter.mpr ⟨mem_univ _,ho x⟩⟩
    choose f hf best using pick
    let u := fun x => if N ≤ P.rank x + a then o x else f x
    refine ⟨u,fun x => ?_,?_⟩
    · unfold u
      split
      · exact ho x
      · exact (mem_filter.mp (hf x)).2
    intro x hx i hi
    have eq (j : I) : (children d x).filter (fun y => u y = j) =
        (children d x).filter (fun y => o y = j) := by
      apply filter_congr
      intro y hy
      obtain ⟨e,ne⟩ := (mem_filter.mp hy).2
      have h := P.earlier y (by rw [e]; exact Ne.symm ne)
      rw [e] at h
      simp [u,show N ≤ P.rank y + a by omega]
    rw [eq,eq]
    by_cases h : N ≤ P.rank x + a
    · simpa [u,h] using g x h i hi
    · simpa [u,h] using best x i (mem_filter.mpr ⟨mem_univ _,hi⟩)

/-- Finite rank layers suffice, including on the empty diagram. -/
theorem select : ∃ o : X → I, (∀ x, x ∈ P.active (o x)) ∧ P.Greedy o := by
  let N := univ.sup P.rank + 1
  obtain ⟨o,h,g⟩ := P.stage N (fun x => Nat.lt_succ_of_le (le_sup (mem_univ x))) N
  exact ⟨o,h,fun x => g x (by omega)⟩

variable (o : X → I) (h : ∀ x, x ∈ P.active (o x))

/-- Keep exactly the selected copies, with original footprints and ranks. -/
noncomputable def thin (h : ∀ x, x ∈ P.active (o x)) : Replica d I where
  footprint := P.footprint
  active i := univ.filter fun x => o x = i
  owner := o
  rank := P.rank
  earlier := P.earlier
  inside i x hx := P.inside i ((mem_filter.mp hx).2 ▸ h x)
  runs x := by simp

omit [Fintype I] in
/-- Each retained equation was active in the same chart. -/
theorem subset (i : I) : (P.thin o h).active i ⊆ P.active i := by
  intro x hx
  exact (mem_filter.mp hx).2 ▸ h x

omit [Fintype I] in
/-- No active replica remains. -/
theorem unique : (P.thin o h).Single := fun _ _ hx => (mem_filter.mp hx).2

/-- The parent of each retained chart is itself. Even a newly exposed
read has its old port because the destination equation survives. -/
def inclusion : P.charts.Refinement (P.thin o h).charts (Hom.id _) where
  parent := id
  vertices i _ _ hx := by
    rcases hx with hx | ⟨y,hy,rfl⟩
    · exact .inl (P.subset o h i hx)
    · exact .inr ⟨y,P.subset o h i hy,rfl⟩
  gates i _ _ hx := P.subset o h i hx

omit [Fintype I] in
/-- Restricting and assembling commutes on both words and occurrence tags. -/
theorem assemble (a : P.charts.Matching (words W)) :
    (P.thin o h).charts.join (P.charts.pull _ (P.inclusion o h) a) = P.charts.join a := by
  rw [SiteCover.naturality,Assignment.restrict_id]

/-- Extra active copies, measured relative to the plan's designated owners. -/
noncomputable def extras := ∑ i, ((P.active i).filter fun x => P.owner x ≠ i).card

omit [Fintype X] in
/-- Removing all replicas makes every fee immaterial. -/
theorem zero (s : P.Single) : P.extras = 0 := by
  have e (i : I) : (P.active i).filter (fun x => P.owner x ≠ i) = ∅ := by
    ext x
    simp only [mem_filter,notMem_empty,iff_false]
    exact fun hx => hx.2 (s i x hx.1)
  simp [extras,e]

omit [Fintype I] in
/-- A demanded predecessor stays local on a path, so each paid destination
was already billed in the very same chart. -/
theorem paid_subset (g : P.Greedy o) (lin : LinearReads d) (i : I) :
    (P.thin o h).paid i ⊆ P.paid i := by
  intro y hy
  obtain ⟨ha,hb⟩ := (billed ..).mp hy
  refine (P.billed i y).mpr ⟨P.subset o h i ha,?_⟩
  have ey : o y = i := (mem_filter.mp ha).2
  by_cases e : d y = y
  · exact .inl e
  refine .inr fun old => ?_
  have pos := card_pos.mpr (show ((children d (d y)).filter fun z => o z = i).Nonempty from
    ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl,Ne.symm e⟩,ey⟩⟩)
  obtain ⟨z,hz⟩ := card_pos.mp (pos.trans_le (g _ i old))
  obtain ⟨hc,he⟩ := mem_filter.mp hz
  obtain ⟨eq,ne⟩ := (mem_filter.mp hc).2
  have zy := lin z y (by rw [eq]; exact Ne.symm ne) e eq
  subst z
  exact hb.resolve_left e (mem_filter.mpr ⟨mem_univ _,he.symm.trans ey⟩)

omit [Fintype X] in
/-- Tariff as an affine function of the fee. -/
theorem tariff (p : ℕ) : P.cost p = Fintype.card I + P.entries + p * P.extras := rfl

/-- For any licence closed under thinning, every attainable path budget
is attainable without duplicated execution, even at fee zero. -/
theorem budgets (lin : LinearReads d) (ok : Replica d I → Prop)
    (stable : ∀ (Q : Replica d I) f t, ok Q → ok (Q.thin f t)) (p b : ℕ) :
    (∃ Q, ok Q ∧ Q.cost p ≤ b) ↔ (∃ Q, ok Q ∧ Q.Single ∧ Q.cost p ≤ b) := by
  constructor
  · rintro ⟨Q,hq,hb⟩
    obtain ⟨f,t,g⟩ := Q.select
    refine ⟨_,stable Q f t hq,Q.unique f t,le_trans ?_ hb⟩
    rw [tariff,tariff,zero _ (Q.unique f t),mul_zero,add_zero]
    exact le_trans (Nat.add_le_add_left (sum_le_sum fun i _ =>
      card_le_card (Q.paid_subset f t g lin i)) _) (Nat.le_add_right _ _)
  · rintro ⟨Q,hq,_,hb⟩
    exact ⟨Q,hq,hb⟩

end Incidence.Replica
