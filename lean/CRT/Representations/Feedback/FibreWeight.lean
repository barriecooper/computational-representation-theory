module

public import CRT.Representations.Feedback.ExactTree

/-!
# Counting the induced forest

For one fibre count its vertices and its internal schedule links.
The difference counts components by the leaf recurrence. The cut
criterion is equivalent to at most one component, including empty fibres.
These semantic sums are for proofs only, outside recognition.
-/

@[expose] public section
namespace Incidence.ChargedRunner.Weight
open scoped Classical
variable {I : Type} [Fintype I] {J : Set I} {e : I → I → Prop} (R : I → Prop)

/-- Indicator for proof-side finite sums. -/
noncomputable def unitOf (p : Prop) : ℕ := if p then 1 else 0

/-- Number of fibre vertices among current labels. -/
noncomputable def vertices (J : Set I) := ∑ x, unitOf (x ∈ J ∧ R x)

/-- Number of internal directed attachments (one per undirected edge). -/
noncomputable def hits (e : I → I → Prop) := ∑ x, ∑ y, unitOf (e x y ∧ R x ∧ R y)

/-- Number of components in the induced forest, via vertices minus edges. -/
noncomputable def parts (J : Set I) (e : I → I → Prop) := vertices R J - hits R e

/-- No nonconstant uncut colouring on this fibre. -/
def Mono (J : Set I) (e : I → I → Prop) :=
  ∀ c : I → Bool, (∀ x y, e x y → R x → R y → c x = c y) →
    ∀ x ∈ J, ∀ y ∈ J, R x → R y → c x = c y

private theorem addVertex {j : I} (n : j ∉ J) :
    vertices R (insert j J) = vertices R J + unitOf (R j) := by
  have a (x : I) : unitOf (x ∈ insert j J ∧ R x) =
      unitOf (x ∈ J ∧ R x) + if x = j then unitOf (R j) else 0 := by
    by_cases h : x = j
    · subst x; simp [unitOf,n]
    simp [unitOf,h]
  simp only [vertices,a,Finset.sum_add_distrib]
  simp

private theorem addLink (s : Schedule I J e) (i : I) {j : I} (n : j ∉ J) :
    hits R (fun x y => e x y ∨ x = i ∧ y = j) = hits R e + unitOf (R i ∧ R j) := by
  have a (x y : I) : unitOf ((e x y ∨ x = i ∧ y = j) ∧ R x ∧ R y) =
      unitOf (e x y ∧ R x ∧ R y) +
      if x = i then (if y = j then unitOf (R i ∧ R j) else 0) else 0 := by
    have bad : ¬ e i j := fun h => n (s.internal _ _ h).2
    by_cases h : x = i
    · subst x; by_cases k : y = j
      · subst y; simp [unitOf,bad]
      simp [unitOf,k]
    simp [unitOf,h]
  simp only [hits,a,Finset.sum_add_distrib]
  simp [Finset.sum_ite_irrel]

omit [Fintype I] in
private theorem cuts (s : Schedule I J e) {i j : I} (m : i ∈ J) (n : j ∉ J) :
    Mono R (insert j J) (fun x y => e x y ∨ x = i ∧ y = j) ↔
      Mono R J e ∧ (R j → (∃ x ∈ J, R x) → R i) := by
  have ne (x) (u : x ∈ J) : x ≠ j := by rintro rfl; contradiction
  constructor
  · intro h
    constructor
    · intro c a x u y v p q
      let d := fun z => if z = j then c i else c z
      have eq (z) (k : z ∈ J) : d z = c z := by simp [d,ne z k]
      rw [← eq x u,← eq y v]
      apply h d _ x (.inr u) y (.inr v) p q
      rintro l r (z|⟨rfl,rfl⟩) w b
      · rw [eq l (s.internal _ _ z).1,eq r (s.internal _ _ z).2]
        exact a _ _ z w b
      simp [d]
    rintro p ⟨x,u,q⟩
    by_contra bad
    have k := h (fun z => decide (z = j)) (by
      rintro l r (z|⟨rfl,rfl⟩) w _
      · simp [ne l (s.internal _ _ z).1,ne r (s.internal _ _ z).2]
      contradiction) x (.inr u) j (.inl rfl) q p
    simp [ne x u] at k
  rintro ⟨h,a⟩ c d
  have b := h c (fun x y z => d x y (.inl z))
  have k (x) (u : x ∈ J) (p : R x) (q : R j) : c x = c j := by
    have r := a q ⟨x,u,p⟩
    exact (b x u i m p r).trans (d i j (.inr ⟨rfl,rfl⟩) r q)
  rintro x (rfl|u) y (rfl|v) p q
  · rfl
  · exact (k y v q p).symm
  · exact k x u p q
  exact b x u y v p q

/-- A forest has no more edges than vertices. It has zero components
exactly when empty, and at most one precisely when the fibre passes. -/
theorem forest (s : Schedule I J e) :
    hits R e ≤ vertices R J ∧
    (parts R J e = 0 ↔ ¬ ∃ x ∈ J, R x) ∧
    (parts R J e ≤ 1 ↔ Mono R J e) := by
  unfold parts
  induction s with
  | root i =>
    have a : vertices R {i} = unitOf (R i) := by
      have h (x : I) : unitOf (x ∈ ({i} : Set I) ∧ R x) =
          if x = i then unitOf (R i) else 0 := by
        by_cases k : x = i <;> simp [k,unitOf]
      simp only [vertices,h]; simp
    rw [a]
    by_cases h : R i <;> simp [hits,unitOf,h,Mono]
  | @attach A f i j prev old fresh ih =>
    rw [addVertex R fresh,addLink R prev i fresh,cuts R prev old fresh]
    have q : (∃ x ∈ insert j A, R x) ↔ R j ∨ ∃ x ∈ A, R x := by simp
    rw [q,← ih.2.2]
    by_cases a : R i
    · have m : ∃ x ∈ A, R x := ⟨_,old,a⟩
      by_cases b : R j <;> simp [unitOf,a,b,m] at * <;> omega
    by_cases b : R j <;> simp [unitOf,a,b] at * <;> grind

end Incidence.ChargedRunner.Weight
