module

public import CRT.Algebraic.Observation.SensorChoice

/-! # Charging for the sensor or supplying its answer

`upgrade` compares access to the noisy bit with access to both
presentations at the same price. `manufacture` measures the cost of
instead computing that bit from the original coordinates.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Parity
open Finset
variable {I J : Type} {n : ℕ}

/-- Retarget every query to an address containing the same bit.
Depth is unchanged even for trees that stop at different levels. -/
theorem readdress {o : State n → I → Bool} {p : State n → J → Bool}
    (a : I → J) (e : ∀ s i, p s (a i) = o s i) (k : ℕ) :
    reads o k ⊆ reads p k := by
  rintro _ ⟨t,h,rfl⟩
  suffices ∃ u : Tree J, u.depth = t.depth ∧ ∀ s, u.run (p s) = t.run (o s) by
    obtain ⟨u,d,r⟩ := this
    exact ⟨u,d.le.trans h,funext r⟩
  clear h
  induction t with
  | leaf q => exact ⟨.leaf q,rfl,fun _ => rfl⟩
  | ask i l r hl hr =>
    obtain ⟨u,d,f⟩ := hl
    obtain ⟨v,b,g⟩ := hr
    exact ⟨.ask (a i) u v,by rw [Tree.depth,d,b,Tree.depth],
      fun s => by simp [Tree.run,e,f,g]⟩

/-- Supplying the extra bit at the fine package price removes the strict
reversal. Apply to the same remaining read budget on both sides. -/
theorem upgrade (hn : 0 < n) (k : ℕ) :
    score n .metered .both k ≤ score n .metered .noisy k :=
  Law.simulation (readdress (fun _ => none) (fun _ _ => rfl) k)
    (coarsePrice hn k) (jointPrice hn k)

-- At one particular input the addresses on the realized path certify
-- the result. This works even for repeated queries and adaptive stopping.
private theorem certificate [DecidableEq I] (t : Tree I) (x : I → Bool) :
    ∃ a : Finset I, a.card ≤ t.depth ∧
      ∀ y, (∀ i ∈ a, y i = x i) → t.run y = t.run x := by
  induction t with
  | leaf q => exact ⟨∅,le_rfl,fun _ _ => rfl⟩
  | ask i l r left right =>
    cases e : x i
    · obtain ⟨a,d,h⟩ := right
      refine ⟨insert i a, (card_insert_le ..).trans (Nat.succ_le_succ
        (d.trans (le_max_right _ _))),?_⟩
      intro y g
      simp [Tree.run,g i (mem_insert_self _ _),e,h y (fun j m => g j (mem_insert_of_mem m))]
    obtain ⟨a,d,h⟩ := left
    refine ⟨insert i a, (card_insert_le ..).trans (Nat.succ_le_succ
      (d.trans (le_max_left _ _))),?_⟩
    intro y g
    simp [Tree.run,g i (mem_insert_self _ _),e,h y (fun j m => g j (mem_insert_of_mem m))]

/-- Computing the supplied sign exactly from individual bits costs n+1
reads, before the separate charge to emit the result. -/
theorem manufacture (n : ℕ) :
    IsLeast {k | (fun s => sign (coarse s)) ∈ reads (@fine n) k} (n+1) := by
  constructor
  · obtain ⟨l,d,e⟩ := partialScan (univ : Finset (Fin n)) (-1) (by norm_num)
    obtain ⟨r,g,h⟩ := scan n
    refine ⟨.ask none l r,by simp [Tree.depth,d,g],?_⟩
    funext s
    have t : r.run (fine s) = target s := congrFun h s
    rw [Function.comp_apply,Tree.run,e,t,signal]
    cases k : s.2 <;> simp [fine,k,target,sign]
  rintro k ⟨t,d,e⟩
  let x : State n := (fun _ => false,false)
  obtain ⟨a,z,h⟩ := certificate t (fine x)
  have out (s : State n) : t.run (fine s) = target s * sign s.2 :=
    (congrFun e s).trans (signal s)
  have full : a = univ := by
    apply eq_univ_of_forall
    intro i
    by_contra m
    cases i with
    | none =>
      let y : State n := (x.1,true)
      have v := h (fine y) (by
        intro j hj
        cases j with
        | none => contradiction
        | some => rfl)
      rw [out,out] at v
      norm_num [x,y,sign,target] at v
    | some i =>
      have v := h (fine (flip i false x)) (by
        intro j hj
        cases j with
        | none => rfl
        | some j =>
          have ne : j ≠ i := by rintro rfl; contradiction
          simp [fine,flip,ne])
      rw [out,out,opposite] at v
      norm_num [flip,x,sign,target] at v
  rw [full,card_univ,Fintype.card_option,Fintype.card_fin] at z
  exact z.trans d

end Incidence.Transcript.Parity
