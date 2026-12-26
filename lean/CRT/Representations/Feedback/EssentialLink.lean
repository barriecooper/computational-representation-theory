module

public import CRT.Representations.Feedback.Discover

/-!
# Each exact tree link is essential

A Boolean split separates the endpoints of any one link while respecting
every other link. This excludes redundant links whenever a connected
subgraph has already been forced by two-label fibres.
-/

@[expose] public section
namespace Incidence.ChargedRunner
variable {I T L O C : Type} {J : Set I} {e : I → I → Prop}

/-- Deleting one directed attachment disconnects even the undirected tree. -/
theorem Schedule.bridge (s : Schedule I J e) (x y : I) (h : e x y) :
    ∃ c : I → Bool, c x ≠ c y ∧ ∀ a b, e a b → c a ≠ c b → a = x ∧ b = y := by
  classical
  induction s with
  | root => contradiction
  | @attach A f i j prev old fresh ih =>
    have ne (a) (m : a ∈ A) : a ≠ j := by rintro rfl; contradiction
    rcases h with k|⟨rfl,rfl⟩
    · obtain ⟨c,d,p⟩ := ih k
      let z := fun a => if a = j then c i else c a
      have eq (a) (m : a ∈ A) : z a = c a := by simp [z,ne a m]
      obtain ⟨u,v⟩ := prev.internal _ _ k
      refine ⟨z,by rw [eq _ u,eq _ v]; exact d,?_⟩
      rintro a b (l|⟨rfl,rfl⟩)
      · obtain ⟨m,n⟩ := prev.internal _ _ l
        rw [eq _ m,eq _ n]
        exact p a b l
      simp [z]
    refine ⟨fun a => decide (a = y),by simp [ne _ old],?_⟩
    rintro a b (l|⟨rfl,rfl⟩)
    · obtain ⟨m,n⟩ := prev.internal _ _ l
      simp [ne _ m,ne _ n]
    simp

/-- A two-label fibre forces direct adjacency in at least one orientation. -/
theorem pairLink [AddMonoid C] {Q : ChargedRunner T L O C} {r : I → T}
    {f : I → I → Bool} (s : Q.Support r f) (t : T) (x y : I) (ne : x ≠ y)
    (pair : ∀ i, t ∈ Q.orbit (r i) ↔ i = x ∨ i = y) :
    f x y = true ∨ f y x = true := by
  classical
  by_contra h
  have p := s t (fun a => decide (a = x)) (by
    intro a b l u v
    rw [pair] at u v
    grind) x y ((pair x).mpr (.inl rfl)) ((pair y).mpr (.inr rfl))
  simp [Ne.symm ne] at p

end Incidence.ChargedRunner
