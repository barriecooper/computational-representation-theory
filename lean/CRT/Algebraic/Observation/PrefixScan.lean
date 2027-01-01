module

public import CRT.Algebraic.Observation.TapeAccounting

/-!
# A prefix gate before a paid scan

Branch on distinct fair target signs. Stop at the first negative and
only pay for the remaining coordinates when the whole gate succeeds.
The leaf code is zero on failure and exact on success.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Parity.Paid
open Finset

open Fair
variable {d n : ℕ} {I : Type}

variable (a : Tilt)

/-- Restricting an invariant payoff to one branch of a fresh sign halves its mean.
This uses the tilted mass, including its independent error coordinate. -/
theorem half (i : Fin n) (f : State n → ℝ) (h : ∀ s, f (flip i false s) = f s) :
    (a.dist n).avg (fun s => if s.1 i then 0 else f s) = (a.dist n).avg f / 2 := by
  unfold Law.avg
  let v := fun s : State n => (a.dist n).mass s *
    (if s.1 i then 0 else f s)
  have e : (∑ s, v (flip i false s)) = ∑ s, v s :=
    Equiv.sum_comp (involution i false).toPerm v
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  change (∑ s, v s) * 2 = _
  rw [mul_two]
  conv_lhs => lhs; rw [← e]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  have w : (a.dist n).mass (flip i false s) = (a.dist n).mass s := rfl
  simp only [v,w,h]
  cases b : s.1 i <;> simp [flip,b]

private theorem gateAux (B C : Finset (Fin n)) :
    ∃ (t : Reader n) (w : State n → ℝ),
      (∀ s, t.run (fine s) = if ∀ i ∈ B, s.1 i = false then
        ∏ i ∈ C, sign (s.1 i) else 0) ∧
      (∀ s, (t.count (fine s) : ℝ) ≤ w s) ∧
      (∀ i ∉ B, ∀ s, w (flip i false s) = w s) ∧
      (a.dist n).avg w = 2 + ((C.card:ℝ)-2)/2^B.card ∧
      (a.dist n).avg (fun s => if ∀ i ∈ B, s.1 i = false then 1 else 0) = 1/2^B.card := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    obtain ⟨t,d,e⟩ := partialScan C 1 (by norm_num)
    refine ⟨t,fun _ => C.card,fun s => by simpa using e s,fun s => ?_,
      fun _ _ _ => rfl,?_,?_⟩
    · dsimp only
      exact_mod_cast (t.bounded (fine s)).trans_eq d
    · simp [Law.avg,← sum_mul,(a.dist n).total]
    · simp [Law.avg,(a.dist n).total]
  | @insert i B hi ih =>
    obtain ⟨t,w,r,c,k,v,p⟩ := ih
    refine ⟨.ask (some i) (.leaf .zero) t, fun s => 1 + (if s.1 i then 0 else w s),
      ?_,?_,?_,?_,?_⟩
    · intro s
      cases h : s.1 i <;> simp [Tree.run,fine,h,Quote.value,r]
    · intro s
      have e := c s
      cases h : s.1 i <;> simp [Tree.count,Tree.logbook,fine,h] at e ⊢
      linarith
    · intro j hj s
      simp only [mem_insert,not_or] at hj
      dsimp only
      rw [k j hj.2]
      simp [flip,Ne.symm hj.1]
    · have h := half a i w (k i hi)
      rw [v] at h
      unfold Law.avg at h ⊢
      simp only [mul_add,mul_one,sum_add_distrib,(a.dist n).total,h,
        card_insert_of_notMem hi,pow_succ]
      ring
    · let f : State n → ℝ := fun s => if ∀ j ∈ B, s.1 j = false then 1 else 0
      have h := half a i f (by
        intro s
        have e (j : Fin n) (m : j ∈ B) : (flip i false s).1 j = s.1 j := by
          simp [flip,show j ≠ i by rintro rfl; contradiction]
        unfold f
        simp +contextual [e])
      change (a.dist n).avg f = _ at p
      rw [p] at h
      rw [card_insert_of_notMem hi,pow_succ,← div_div,← h]
      congr 1
      funext s
      cases b : s.1 i <;> simp [b,f]

/-- Attain a dyadic fraction of success inside one deterministic tape,
without using any coins for the gate. -/
theorem gate (k : ℕ) (hk : k ≤ n) :
    ∃ t : Reader n, expense a fine t ≤ 2 + (((n-k : ℕ) : ℝ)-2)/2^k ∧
      1 - loss a fine t = 1/2^k := by
  classical
  obtain ⟨B,_,b⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k) (by simpa)
  obtain ⟨t,w,r,c,_,e,p⟩ := gateAux a B (univ \ B)
  rw [card_sdiff_of_subset (subset_univ B),card_univ,Fintype.card_fin,b] at e
  rw [b] at p
  refine ⟨t,?_,?_⟩
  · rw [← e]
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (c s) ((a.dist n).pos s).le
  · rw [← p]
    unfold loss Law.risk Law.avg
    conv_lhs => lhs; rw [← (a.dist n).total]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    simp only [Function.comp_apply,r]
    split
    · next h =>
      have z : target s = ∏ i ∈ univ \ B, sign (s.1 i) := by
        unfold target
        rw [← prod_sdiff (subset_univ B),prod_eq_one (s := B)
          (fun i m => by simp [h i m,sign]),mul_one]
      rw [z]
      ring
    · rw [sub_zero,unit]
      ring

end Incidence.Transcript.Parity.Paid
