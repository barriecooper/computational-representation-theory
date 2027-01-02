module

public import CRT.Algebraic.Observation.TapeAccounting

/-!
# Finite optimisation without an a priori read bound

Questions of known value can be bypassed on each frozen tape. The
recursive menu below is deliberately unpruned. It certifies the two
directions needed to optimise by a faster cell algorithm.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Parity.Paid
open Finset

open Fair
variable {d n : ℕ} {I : Type}

variable [Fintype I]

/-- Stop or ask any address and use two independently chosen smaller trees. -/
def stock (I : Type) [Fintype I] : ℕ → List (Tree I)
  | 0 => [.leaf .zero,.leaf (.half true),.leaf (.half false),.leaf (.full true),.leaf (.full false)]
  | h+1 => stock I 0 ++ univ.toList.flatMap fun i =>
      (stock I h).flatMap fun l => (stock I h).map fun r => .ask i l r

/-- Only addresses from U are still unknown. Elimination preserves the output
on this cell and weakly decreases the number of reads on each input. -/
theorem shorten (t : Tree I) (U : Finset I) (x : I → Bool) (k : ℕ) (bound : U.card ≤ k) :
    ∃ r ∈ stock I k, ∀ y : I → Bool, (∀ i ∉ U, y i = x i) →
      r.run y = t.run y ∧ r.count y ≤ t.count y := by
  classical
  induction t generalizing U x k with
  | leaf q =>
    refine ⟨.leaf q,?_,fun _ _ => ⟨rfl,le_rfl⟩⟩
    suffices g : Tree.leaf q ∈ stock I 0 by
      cases k with
      | zero => exact g
      | succ => rw [stock]; exact List.mem_append_left _ g
    cases q with
    | zero => simp [stock]
    | full b => cases b <;> simp [stock]
    | half b => cases b <;> simp [stock]
  | ask i l r L R =>
    by_cases m : i ∈ U
    · cases k with
      | zero => have := card_pos.mpr ⟨i,m⟩; omega
      | succ k =>
        have h : (U.erase i).card ≤ k := by rw [card_erase_of_mem m]; omega
        obtain ⟨v,hv,ev⟩ := L _ (Function.update x i true) _ h
        obtain ⟨w,hw,ew⟩ := R _ (Function.update x i false) _ h
        refine ⟨.ask i v w,?_,?_⟩
        · rw [stock]
          exact List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨i,by simp,List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨w,hw,rfl⟩⟩⟩)
        intro y e
        have b (j : I) (hj : j ∉ U.erase i) : y j = Function.update x i (y i) j := by
          by_cases z : j = i
          · simp [z]
          · rw [Function.update_of_ne z,e j (by simpa [z] using hj)]
        cases a : y i
        · rw [a] at b
          simpa [Tree.count,Tree.logbook,Tree.run,a] using ew y b
        · rw [a] at b
          simpa [Tree.count,Tree.logbook,Tree.run,a] using ev y b
    · cases a : x i
      · obtain ⟨v,hv,ev⟩ := R _ x _ bound
        refine ⟨v,hv,fun y e => ?_⟩
        have z := ev y e
        simp [Tree.count,Tree.logbook,Tree.run,e i m,a]
        exact ⟨z.1,z.2.trans (Nat.le_succ _)⟩
      · obtain ⟨v,hv,ev⟩ := L _ x _ bound
        refine ⟨v,hv,fun y e => ?_⟩
        have z := ev y e
        simp [Tree.count,Tree.logbook,Tree.run,e i m,a]
        exact ⟨z.1,z.2.trans (Nat.le_succ _)⟩

/-- Exact test for any attainable gain threshold and expected read allowance
in tape totals. The right hand side searches only finite lists on a finite domain.
It makes no assertion that drawing an entire tape is cheapest in draw price. -/
theorem frontier (a : Tilt) (o : State n → I → Bool) (b v : ℝ) :
    (∃ P : Plan I Quote d, cost a o (tree P) ≤ b ∧ v ≤ reward a o (tree P)) ↔
    ∃ f : Tape d → Tree I, (∀ u, f u ∈ stock I (Fintype.card I)) ∧
      cost a o f ≤ b ∧ v ≤ reward a o f := by
  constructor
  · rintro ⟨P,h,k⟩
    have good (u : Tape d) : ∃ t ∈ stock I (Fintype.card I), ∀ y,
        t.run y = (tree P u).run y ∧ t.count y ≤ (tree P u).count y := by
      obtain ⟨t,m,e⟩ := shorten (tree P u) univ (fun _ => false) _ (card_univ.le)
      exact ⟨t,m,fun y => e y (by simp)⟩
    choose f hf ef using good
    refine ⟨f,hf,le_trans ?_ h,k.trans ?_⟩
    · apply sum_le_sum
      intro u _
      unfold expense Law.avg
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ ((a.dist n).pos s).le
      dsimp only
      exact_mod_cast (ef u (o s)).2
    · apply sum_le_sum
      intro u _
      have e : (f u).run = (tree P u).run := funext fun y => (ef u y).1
      simp only [loss,e,le_refl]
  · rintro ⟨f,_,c,r⟩
    obtain ⟨P,h⟩ := realize f
    exact ⟨P,h.symm ▸ c,h.symm ▸ r⟩

end Incidence.Transcript.Parity.Paid
