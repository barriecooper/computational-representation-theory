module

public import CRT.Execution.Observers.ReplayTransport

/-! # Projection without freshness or output-reflection assumptions -/

@[expose] public section

namespace Incidence.RootedPorts.Replay
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {P : RootedPorts V} {Q : RootedPorts W} (f : P.Substitution Q)

def outs (Q : RootedPorts W) := Finset.univ.image Q.output

/-- Cache coarse outputs even after the last fine representative dies. -/
def retain (r : Finset W) (v : V) (c : Finset V) :=
  c.image f.vertex ∪ (outs Q ∩ insert (f.vertex v) r)

def charge (r : Finset W) (v : V) := if f.vertex v ∈ r then 0 else 1

/-- Work and a sufficient peak. Skipped steps leave the current allocation
available for the next deletion, even if the fine result dies immediately. -/
def price : Finset W → Plan V → ℕ × ℕ
  | _, [] => (0,0)
  | r, (v,c)::xs =>
    let next := price (retain f r v c) xs
    (charge f r v + next.1,max (r.card + charge f r v) next.2)

variable {s a : Finset V} {r : Finset W} {u : Plan V} {b : ℕ}

omit [DecidableEq V] in
theorem price_bound (a : Finset V) (r : Finset W) (u : Plan V)
    (h : r ⊆ a.image f.vertex ∪ outs Q) :
    (price f r u).1 ≤ u.length ∧ (price f r u).2 ≤ high a u + (outs Q).card := by
  induction u generalizing a r with
  | nil => simp [price]
  | cons x xs ih =>
    obtain ⟨v,c⟩ := x
    have sub : retain f r v c ⊆ c.image f.vertex ∪ outs Q :=
      Finset.union_subset_union (Finset.Subset.refl _) Finset.inter_subset_left
    obtain ⟨k,l⟩ := ih _ _ sub
    have bound := (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right Finset.card_image_le _))
    have cost : charge f r v ≤ 1 := by unfold charge; split <;> decide
    simp only [price,high,List.length_cons]
    omega

theorem project_run (ok : valid P s a u (outs P) = true)
    (lower : a.image f.vertex ⊆ r) (upper : r ⊆ a.image f.vertex ∪ outs Q)
    (bound : (price f r u).2 ≤ b) :
    Run Q (s.image f.vertex) b r (outs Q) (price f r u).1 := by
  induction u generalizing a r with
  | nil =>
    rw [valid,decide_eq_true_eq] at ok
    have e : (outs P).image f.vertex = outs Q := by
      ext w
      simp only [outs,Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨_,⟨i,rfl⟩,rfl⟩
        exact ⟨_,f.output i⟩
      rintro ⟨j,rfl⟩
      obtain ⟨i,rfl⟩ := (finCongr f.count).surjective j
      exact ⟨_,⟨i,rfl⟩,(f.output i).symm⟩
    rw [ok,e] at lower upper
    rw [Finset.union_idempotent] at upper
    rw [Finset.Subset.antisymm upper lower]
    exact .start _
  | cons x xs ih =>
    obtain ⟨v,c⟩ := x
    rw [valid,Bool.and_eq_true] at ok
    obtain ⟨m,_,inputs,sub,_⟩ := of_decide_eq_true ok.1
    simp only [price,max_le_iff] at bound ⊢
    have step : Run Q (s.image f.vertex) b r (insert (f.vertex v) r) (charge f r v) := by
      unfold charge
      split
      · rename_i h
        rw [Finset.insert_eq_of_mem h]
        exact .start _
      rename_i fresh
      refine .compute (.start _) (Finset.mem_image_of_mem _ m) fresh ?_ (by
        simpa [charge,fresh] using bound.1)
      intro i
      obtain ⟨j,rfl⟩ := (finCongr (f.arity v)).surjective i
      change Q.operand _ (Fin.cast (f.arity v) j) ∈ _
      rw [f.operand]
      exact lower (Finset.mem_image_of_mem _ (inputs j))
    have small : retain f r v c ⊆ insert (f.vertex v) r := by
      apply Finset.union_subset _ Finset.inter_subset_right
      have e := Finset.image_mono f.vertex sub
      rw [Finset.image_insert] at e
      exact e.trans (Finset.insert_subset_insert _ lower)
    have keep (j) (h : Q.output j ∈ insert (f.vertex v) r) : Q.output j ∈ retain f r v c :=
      Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),h⟩)
    exact (step.drop small keep).append (ih ok.2 Finset.subset_union_left
      (Finset.union_subset_union (Finset.Subset.refl _) Finset.inter_subset_left) bound.2)

theorem sticky (ok : valid P s ∅ u (outs P) = true) :
    ∃ vs, valid Q (s.image f.vertex) ∅ vs (outs Q) = true ∧
      high ∅ vs ≤ (price f ∅ u).2 ∧ vs.length = (price f ∅ u).1 :=
  group (project_run f ok (by simp) (by simp) le_rfl) rfl

end Incidence.RootedPorts.Replay
