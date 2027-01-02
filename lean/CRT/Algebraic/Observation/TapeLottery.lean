module

public import CRT.Algebraic.Observation.SecondQuery

/-!
# Sharp attainability at the first three caps

Use gate trees as deterministic arms. All costs and rewards in this
module are totals over tapes, to be divided by their common count.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Parity.Paid
open Finset

open Fair
variable {d n : ℕ} {I : Type}

variable (a : Tilt)

/-- Exactly k of the equiprobable slots run the chosen tree. -/
theorem slots (k : ℕ) (h : k ≤ 2^d) (t : Reader n) :
    ∃ f : Tape d → Reader n, cost a fine f = k * expense a fine t ∧
      reward a fine f = k * (1 - loss a fine t) := by
  classical
  obtain ⟨S,_,s⟩ := exists_subset_card_eq (s := (univ : Finset (Tape d))) (n := k)
    (by rw [card_univ,size]; exact h)
  let z : Reader n := .leaf .zero
  have r : loss a fine z = 1 := a.blind n
  have c : expense a fine z = 0 := by simp [expense,z,Law.avg,Tree.count,Tree.logbook]
  refine ⟨fun u => if u ∈ S then t else z,?_,?_⟩
  · simp only [cost,apply_ite (expense a fine),c,← sum_filter]
    simp [s]
  · have e (u : Tape d) : 1 - loss a fine (if u ∈ S then t else z) =
        if u ∈ S then 1 - loss a fine t else 0 := by split <;> simp [r]
    simp only [reward,e,← sum_filter]
    simp [s]
    ring

/-- Scan on k selected tapes. -/
theorem scans (k : ℕ) (h : k ≤ 2^d) :
    ∃ f : Tape d → Reader n, cost a fine f ≤ k * (n:ℝ) ∧ reward a fine f = k := by
  obtain ⟨t,c,g⟩ := gate a (n := n) 0 (Nat.zero_le _)
  obtain ⟨f,b,r⟩ := slots a k h t
  simp at c g
  exact ⟨f,by rw [b]; exact mul_le_mul_of_nonneg_left c (by positivity),by rw [r,g,sub_zero,mul_one]⟩

/-- Matching the free gain under one mean read is possible precisely when
the number of signs divides the tape count, even for arbitrary stopping. -/
theorem match_iff (hn : 2 ≤ n) :
    (∃ f : Tape d → Reader n, cost a fine f ≤ 2^d ∧ (2:ℝ)^d ≤ n * reward a fine f) ↔
      n ∣ 2^d := by
  constructor
  · rintro ⟨f,b,g⟩
    obtain ⟨gp,ps,c⟩ := band a hn f
    have h := (rigid (by exact_mod_cast hn : (2:ℝ) ≤ n) gp ps c b g).2.2.1
    exact ⟨(starts f).card,by exact_mod_cast h.symm⟩
  · rintro ⟨k,h⟩
    have e : (2:ℝ)^d = n*k := by exact_mod_cast h
    obtain ⟨f,c,g⟩ := scans a (n := n) (d := d) k (by rw [h]; exact Nat.le_mul_of_pos_left k (by omega))
    exact ⟨f,by rw [e,mul_comm]; exact c,by rw [g,e]⟩

/-- Two bits attain exactly gain one eighth. -/
theorem two : IsGreatest {r | ∃ f : Tape 2 → Reader 6,
    cost a fine f ≤ 4 ∧ reward a fine f = r} (1/2) := by
  obtain ⟨t,c,g⟩ := gate a (n := 6) 1 (by decide)
  obtain ⟨f,b,h⟩ := slots a (d := 2) 1 (by decide) t
  norm_num at c g b h
  refine ⟨⟨f,by linarith,by linarith⟩,?_⟩
  rintro _ ⟨p,e,rfl⟩
  exact four a p e

private theorem splitSum (F : Tape (d+1) → ℝ) :
    ∑ u, F u = (∑ u : Tape d, F (pushBit true u)) + ∑ u : Tape d, F (pushBit false u) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).sum_comp F,
    Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

/-- One full scan, one four-sign gate, six zero emissions. -/
theorem three : ∃ f : Tape 3 → Reader 6, cost a fine f ≤ 8 ∧ reward a fine f = 17/16 := by
  obtain ⟨t,c,g⟩ := gate a (n := 6) 4 (by decide)
  obtain ⟨l,b,h⟩ := slots a (d := 2) 1 (by decide) t
  obtain ⟨r,e,k⟩ := scans a (n := 6) (d := 2) 1 (by decide)
  let f : Tape 3 → Reader 6 := fun u => if u 0 then l (Fin.tail u) else r (Fin.tail u)
  have p : cost a fine f = cost a fine l + cost a fine r := by
    unfold cost
    rw [splitSum]
    simp only [f,pushBit,Fin.cons_zero,Fin.tail_cons,ite_true,Bool.false_eq_true,ite_false]
  have q : reward a fine f = reward a fine l + reward a fine r := by
    unfold reward
    rw [splitSum]
    simp only [f,pushBit,Fin.cons_zero,Fin.tail_cons,ite_true,Bool.false_eq_true,ite_false]
  norm_num at c g b h e k
  exact ⟨f,by linarith,by linarith⟩

end Incidence.Transcript.Parity.Paid
