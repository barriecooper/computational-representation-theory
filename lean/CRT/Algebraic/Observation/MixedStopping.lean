module

public import CRT.Algebraic.Observation.CausalCharge

/-!
# Innovation at a mixed stopping boundary

Use the independent product on physical states and tapes. Only the actual
mixed prefixes, never the unused suffix, define the observation process.
`Plan.account` uses the stopped isometry. `Adapter.gain` compares two
fully stopped readers, including the cost in risk of a restricted decoder.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Fair
open Finset
open scoped Classical

variable {I J A S : Type} {d : ℕ} {x : S → I → Bool} {y : S → J → Bool}

/-- The tape is independent even if the draw count depends on the state. -/
def joint [Fintype S] (μ : Law S) (d : ℕ) : Law (Tape d × S) where
  mass w := μ.mass w.2 / 2^d
  pos w := div_pos (μ.pos _) (by positivity)
  total := by
    rw [Fintype.sum_prod_type]
    simp [← sum_div,μ.total]

namespace Plan

/-- The observer sees exactly the realised record. -/
def record (P : Plan I A d) (x : S → I → Bool) (w : Tape d × S) :=
  P.log w.1 (x w.2)

/-- Any statistic of the execution uses the existing sampling convention. -/
theorem integrate [Fintype S] (μ : Law S) (P : Plan I A d) (x : S → I → Bool)
    (g : S → Record I → A → ℝ) :
    (joint μ d).avg (fun w => g w.2 (P.record x w) (P.answer w.1 (x w.2))) =
      sample μ x P g := by
  simp only [sample,mean,Law.avg,joint,record,Fintype.sum_prod_type,Finset.sum_div,
    div_mul_eq_mul_div]

/-- A prefix that already reached a leaf fixes the full log and emitted answer. -/
theorem ended (P : Plan I A d) (a b : I → Bool) (u v : Tape d) (k : ℕ)
    (h : (P.log u a).length ≤ k) (e : (P.log u a).take k = (P.log v b).take k) :
    P.log u a = P.log v b ∧ P.answer u a = P.answer v b := by
  induction P generalizing k with
  | stop => exact ⟨rfl,rfl⟩
  | ask i l r hl hr =>
    cases k with
    | zero => simp [log] at h
    | succ k =>
      cases p : a i <;> cases q : b i <;> simp [log,p,q] at e h
      · simpa [answer,log,p,q] using hr _ _ k h e
      · simpa [answer,log,p,q] using hl _ _ k h e
  | draw l r hl hr =>
    cases k with
    | zero => simp [log] at h
    | succ k =>
      cases p : u 0 <;> cases q : v 0 <;> simp [log,p,q] at e h
      · simpa [answer,log,p,q] using hr _ _ k h e
      · simpa [answer,log,p,q] using hl _ _ k h e

variable [Fintype S] (μ : Law S) (P : Plan I A d) (x : S → I → Bool) (f : S → ℝ)

/-- Padded after the leaf, with the canonical mean on each reached cell. -/
def process : Law.Stream (joint μ d) (fun w => f w.2) (Record I) where
  obs k w := (P.record x w).take k
  nested k := by
    intro a b h
    simpa [List.take_take] using congrArg (List.take k) h
  M k := (joint μ d).mean (fun w => (P.record x w).take k) (fun w => f w.2)
  post _ := Law.project ..

/-- Exact stopped variation identity at any observation horizon. Use the
maximum log length to include every branch. -/
theorem account (n : ℕ) (g : Tape d × S → ℝ)
    (seen : Determines ((P.process μ x f).obs n) g) :
    let p := P.process μ x f
    let ν := joint μ d
    let τ := fun w => (P.record x w).length
    ν.risk (fun w => f w.2) g +
      ν.avg (fun w => ∑ k ∈ range n, (Law.Stream.live τ k w)^2 * (p.diff k w)^2) =
      ν.risk (fun w => f w.2) (p.M 0) + ν.risk (p.M n) g := by
  intro p ν τ
  have same (k : ℕ) (a b : Tape d × S) (h : τ a ≤ k)
      (e : p.obs k a = p.obs k b) : P.record x a = P.record x b :=
    (P.ended _ _ _ _ k h e).1
  apply p.stopped _ _ n seen
  · intro k a b e
    unfold Law.Stream.live
    split_ifs with i j j
    · rfl
    · have : τ b = τ a := congrArg List.length (same k b a (by omega) e.symm)
      omega
    · have : τ a = τ b := congrArg List.length (same k a b (by omega) e)
      omega
    · rfl
  · intro k a h
    have eq (b : Tape d × S) : p.obs (k+1) b = p.obs (k+1) a ↔ p.obs k b = p.obs k a := by
      refine ⟨p.nested k b a,fun e => ?_⟩
      exact congrArg (List.take (k+1)) (same k a b h e.symm).symm
    change ν.mean (p.obs (k+1)) _ a = ν.mean (p.obs k) _ a
    unfold Law.mean
    congr 1 <;> apply sum_congr _ (fun _ _ => rfl) <;> ext b <;> simp only [mem_filter,eq]

end Plan

/-- Optimal stopped loss falls by the energy of the two posteriors'
difference. A real decoder gives back exactly its excess squared loss. -/
theorem Adapter.gain [Fintype S] (a : Adapter x y) (μ : Law S) (P : Plan I A d)
    (f : S → ℝ) (g : Tape d × S → ℝ) (ok : Determines ((a.lift P).record y) g) :
    let ν := joint μ d
    let F := fun w : Tape d × S => f w.2
    let old := ν.mean (P.record x) F
    let new := ν.mean ((a.lift P).record y) F
    ν.risk F old = ν.risk F new + ν.risk new old ∧
    ν.risk F g = ν.risk F new + ν.risk new g := by
  intro ν F old new
  have det : Determines ((a.lift P).record y) (P.record x) :=
    fun u v => a.decode P u.2 v.2 u.1 v.1
  exact ⟨(Law.innovation det (ν.project _ F) (ν.project _ F)).2.2,(ν.project _ F).split ok⟩

end Incidence.Transcript.Fair
