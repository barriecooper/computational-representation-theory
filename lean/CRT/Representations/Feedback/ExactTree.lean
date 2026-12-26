module

public import CRT.Representations.Feedback.FibreSupport

/-!
# When one tree suffices

Use exact_iff for a graph built by attaching fresh leaves without
extra links. On precisely this graph the Boolean cut test recovers
the older running-intersection condition.
-/

@[expose] public section
namespace Incidence.ChargedRunner
variable {I T L O C : Type}

/-- Track exactly the inserted links, unlike Tables.Tree which allows extras. -/
inductive Schedule (I : Type) : Set I → (I → I → Prop) → Prop where
  /-- The first index has no test. -/
  | root (i : I) : Schedule I {i} (fun _ _ => False)
  /-- Give a fresh index precisely one incoming test from the old tree. -/
  | attach {J : Set I} {e : I → I → Prop} {i j : I} (prev : Schedule I J e)
      (old : i ∈ J) (fresh : j ∉ J) :
      Schedule I (insert j J) (fun u v => e u v ∨ u = i ∧ v = j)

/-- All endpoints of exact attachments lie among the scheduled labels. -/
theorem Schedule.internal {J : Set I} {e : I → I → Prop} (s : Schedule I J e)
    (i j : I) (h : e i j) : i ∈ J ∧ j ∈ J := by
  induction s with
  | root => contradiction
  | attach _ a _ ih =>
    rcases h with h|⟨rfl,rfl⟩
    · exact ⟨.inr (ih h).1,.inr (ih h).2⟩
    exact ⟨.inr a,.inl rfl⟩

private theorem rebuild {J : Set I} {e f : I → I → Prop} (s : Schedule I J e)
    (bag : I → Set T) (sub : ∀ i j, e i j → f i j)
    (cuts : ∀ t (c : I → Bool),
      (∀ i j, e i j → t ∈ bag i → t ∈ bag j → c i = c j) →
      ∀ i ∈ J, ∀ j ∈ J, t ∈ bag i → t ∈ bag j → c i = c j) :
    Tables.Tree bag f J := by
  classical
  induction s with
  | root => exact .root _
  | @attach J e i j prev old fresh ih =>
    apply Tables.Tree.attach (ih (fun u v h => sub u v (.inl h)) ?_) old fresh
      (sub i j (.inr ⟨rfl,rfl⟩))
    · intro l m t u v
      by_contra bad
      have k := cuts t (fun x => decide (x = j)) (by
        intro a b h _ _
        rcases h with h|⟨rfl,rfl⟩
        · have p := Schedule.internal prev a b h
          simp [show a ≠ j by rintro rfl; exact fresh p.1,
            show b ≠ j by rintro rfl; exact fresh p.2]
        · contradiction) l (.inr m) j (.inl rfl) u v
      simp [show l ≠ j by rintro rfl; contradiction] at k
    · intro t c h a ma b mb u v
      let d := fun x => if x = j then c i else c x
      have same (x) (m : x ∈ J) : d x = c x := by
        simp [d,show x ≠ j by rintro rfl; contradiction]
      rw [← same a ma,← same b mb]
      apply cuts t d _ a (.inr ma) b (.inr mb) u v
      intro x y link p q
      rcases link with link|⟨rfl,rfl⟩
      · obtain ⟨z,w⟩ := Schedule.internal prev x y link
        rw [same x z,same y w]
        exact h x y link p q
      · rw [same _ old]
        simp [d]

/-- A fixed exact spanning tree supports all fibres precisely when it
certifies running intersection. No finiteness of the runner is needed. -/
theorem exact_iff [AddMonoid C] (Q : ChargedRunner T L O C) (r : I → T)
    (e : I → I → Bool) (s : Schedule I Set.univ (fun i j => e i j = true)) :
    Q.Support r e ↔ Tables.Tree (fun i => Q.orbit (r i)) (fun i j => e i j = true) Set.univ :=
  ⟨fun h => rebuild s _ (fun _ _ a => a) (fun t c k i _ j _ => h t c k i j),treeSupport⟩

end Incidence.ChargedRunner
