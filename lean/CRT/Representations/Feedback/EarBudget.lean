module

public import CRT.Representations.Feedback.PlanWork

/-!
# Two schedules when every distinct pair is an ear
The first two entries are always the first accepted pair. Compare
the actual replay with attaching every removed label to the last.
-/

@[expose] public section
namespace Incidence.Ears
open Join
variable {I A T : Type} [DecidableEq I] (d : Input I A)

private theorem boundaryGraft (s : Shape I) (i j : I) : root (graft i j s) = root s := by
  induction s with
  | tip => simp [graft];split <;> rfl
  | join _ _ a _ => exact a

/-- A single insertion adds exactly the parent-child product. -/
theorem graftCost (s : Shape I) (i j : I) (h : distinct s) :
    budget d (graft i j s) = budget d s +
      if i ∈ nodes s then (d.rows i).length * (d.rows j).length else 0 := by
  induction s with
  | tip x =>
    by_cases e : x = i
    · subst x; simp [graft,nodes,budget,root]
    simp [graft,nodes,e,Ne.symm e]
  | join l r a b =>
    have z : i ∈ nodes l → i ∉ nodes r := fun a => Finset.disjoint_left.mp h.2.2 a
    simp only [graft,budget,boundaryGraft,a h.1,b h.2.1,nodes,Finset.mem_union]
    split_ifs <;> first | omega | tauto

/-- A lower bound from a minimum product on distinct labels. -/
theorem floorCost (s : Shape I) (h : distinct s) (m : ℕ)
    (p : ∀ i j, i ≠ j → m ≤ (d.rows i).length * (d.rows j).length) :
    (nodes s).card * m ≤ budget d s + m := by
  induction s with
  | tip => simp [nodes,budget]
  | join l r a b =>
    have z := p (root l) (root r) (fun e =>
      Finset.disjoint_left.mp h.2.2 (inside l) (e.symm ▸ inside r))
    specialize a h.1
    specialize b h.2.1
    rw [nodes,Finset.card_union_of_disjoint h.2.2,Nat.add_mul,budget]
    omega

variable (R : I → Set T) (b : I → T → Bool) (ts : List T) (hub : I) (m : ℕ)

/-- Exact path bill for k large labels followed by one singleton. -/
def lineCost (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => k * (m*m) + m

/-- Compare the implemented first-ear traversal and an explicit hub competitor. -/
theorem lineStar (full : ∀ t, t ∈ ts) (ok : ∀ i t, b i t = true ↔ t ∈ R i)
    (free : ∀ J j i, Ear R J j i) (one : (d.rows hub).length = 1)
    (many : ∀ i, i ≠ hub → (d.rows i).length = m)
    (xs : List I) (nd : (xs ++ [hub]).Nodup) :
    let ys := xs ++ [hub]
    ∃ s u, rebuild (recognise b ts ys).1 = some s ∧
      Certified R (labelsOf ys) s ∧ Certified R (labelsOf ys) u ∧
      budget d s = lineCost m xs.length ∧ budget d u = xs.length * m := by
  induction xs with
  | nil =>
    have base : Certified R (labelsOf ([] ++ [hub])) (.tip hub) := by
      rw [show labelsOf ([] ++ [hub]) = {hub} by ext; simp [labelsOf]]
      exact single R hub
    refine ⟨.tip hub,.tip hub,?_,base,base,rfl,?_⟩
    · simp [recognise,peel,pairs,seek,accepts,rebuild]
    simp [budget]
  | cons j xs ih =>
    rw [List.cons_append,List.nodup_cons] at nd
    obtain ⟨s,u,e,a,c,g,h⟩ := ih nd.2
    have jh : j ≠ hub := by intro z; exact nd.1 (by simp [z])
    have y : hub ∈ labelsOf (xs ++ [hub]) := by simp [labelsOf]
    have n : j ∉ labelsOf (xs ++ [hub]) := nd.1
    have cert {v : Shape I} (q : Certified R (labelsOf (xs ++ [hub])) v)
        (i) (z : i ∈ labelsOf (xs ++ [hub])) :
        Certified R (labelsOf (j :: xs ++ [hub])) (graft i j v) := by
      rw [show labelsOf (j :: xs ++ [hub]) = insert j (labelsOf (xs ++ [hub])) by
        ext; simp [labelsOf]]
      exact restore q z n (fun l w => free _ j i l w (by rintro rfl;contradiction))
    obtain ⟨i,z,eq⟩ : ∃ i z, xs ++ [hub] = i :: z := by
      cases xs <;> exact ⟨_,_,rfl⟩
    have old : i ∈ labelsOf (xs ++ [hub]) := by simp [labelsOf,eq]
    have ji : j ≠ i := by rintro rfl;contradiction
    have step : rebuild (recognise b ts (j :: (xs ++ [hub]))).1 = some (graft i j s) := by
      have keep : rest (j :: (xs ++ [hub])) j = xs ++ [hub] := by
        simp only [rest,List.filter_cons,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,
          ↓reduceIte]
        exact List.filter_eq_self.mpr (fun x l => decide_eq_true (by rintro rfl;contradiction))
      have yes := (accept_iff b ts full ok (j :: (xs ++ [hub])) j i).mpr ⟨ji,free _ _ _⟩
      have round : (seek (accepts b ts (j :: (xs ++ [hub]))) (pairs (j :: (xs ++ [hub])))).1 =
          some (j,i) := by
        rw [eq] at yes ⊢
        simp only [pairs,List.flatMap_cons,List.map_cons,List.cons_append,seek]
        simp [yes,show accepts b ts (j :: i :: z) (j,j) = false by simp [accepts]]
      unfold recognise at *
      rw [List.length_cons,peel]
      simp only [round,keep,rebuild,e,Option.map_some]
    refine ⟨_,_,step,cert a i old,cert c hub y,?_,?_⟩
    · rw [graftCost _ _ _ _ a.unique,ite_eq_left ((a.covers i).mpr old),g,many j jh]
      cases xs with
      | nil => simp at eq; simp [← eq.1,one,lineCost]
      | cons x xs =>
        simp at eq
        have xh : x ≠ hub := by
          have := nd.2
          simp at this;tauto
        simp [← eq.1,many x xh,lineCost,Nat.succ_mul,Nat.add_right_comm]
    rw [graftCost _ _ _ _ c.unique,ite_eq_left ((c.covers hub).mpr y),h,one,many j jh]
    simp [Nat.succ_mul]

end Incidence.Ears
