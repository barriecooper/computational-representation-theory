module

public import CRT.Algebraic.Observation.ReadHistory

/-! # When a parity reader acquires information

A history can include repetitions and the error coordinate. Its
posterior is zero until all target addresses have appeared, then
equals parity. The squared innovation is concentrated at completion.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Parity.Tree
open Finset Law.Stream
variable {n : ℕ} (t : Tree (Option (Fin n))) (a : Tilt)

/-- The stream on the purchased coordinates, with the actual prefix
of each path and the finite conditional mean on that prefix. -/
def process : Law.Stream (a.dist n) target (List (Option (Fin n) × Bool)) where
  obs k := t.history k ∘ fine
  nested k x y := t.nested k (fine x) (fine y)
  M k := (a.dist n).mean (t.history k ∘ fine) target
  post _ := (a.dist n).project _ _

/-- All target signs have been asked on this prefix. -/
def complete (k : ℕ) (s : State n) := ∀ i : Fin n, some i ∈ t.asked k (fine s)

/-- Each distinct target address costs at least one executed read. -/
theorem necessary (k : ℕ) (s : State n) (h : t.complete k s) :
    n ≤ t.count (fine s) ∧ n ≤ k := by
  have e : (univ.image (@some (Fin n))) ⊆ (t.asked k (fine s)).toFinset := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact List.mem_toFinset.mpr (h i)
  have b := (card_le_card e).trans (List.toFinset_card_le _)
  rw [card_image_of_injective _ (Option.some_injective _),card_univ,Fintype.card_fin] at b
  simp only [asked,history,List.length_map,List.length_take] at b
  unfold count
  omega

private theorem flip_cell (k : ℕ) (i : Fin n) (s : State n)
    (miss : some i ∉ t.asked k (fine s)) :
    t.history k (fine (flip i false s)) = t.history k (fine s) := by
  symm
  apply replay
  intro j hj
  cases j with
  | none => rfl
  | some j =>
    have ne : j ≠ i := by rintro rfl; contradiction
    simp [fine,flip,ne]

/-- A missing sign can be flipped inside this particular cell with no
change of weight. The choice of flip can depend on the prefix. -/
theorem incomplete (k : ℕ) (s : State n) (h : ¬ t.complete k s) :
    (t.process a).M k s = 0 := by
  classical
  unfold complete at h
  push Not at h
  obtain ⟨i,miss⟩ := h
  let o := t.history k ∘ (@fine n)
  have keep (x : State n) (e : o x = o s) : o (flip i false x) = o s := by
    refine (t.flip_cell k i x ?_).trans e
    change t.history k (fine x) = t.history k (fine s) at e
    simpa only [asked,e] using (show some i ∉ t.asked k (fine s) from miss)
  have eq (x : State n) : o (flip i false x) = o s ↔ o x = o s := by
    refine ⟨fun e => ?_,keep x⟩
    simpa only [involution i false x] using keep (flip i false x) e
  change (a.dist n).mean o target s = 0
  unfold Law.mean
  apply div_eq_zero_iff.mpr
  left
  rw [sum_filter]
  apply cancel i false
  intro x
  simp only [eq x,opposite]
  have w : (a.dist n).mass (flip i false x) = (a.dist n).mass x := rfl
  rw [w]
  split <;> ring

private theorem fixed_cell {T : Type} (o : State n → T) (s : State n)
    (h : ∀ x, o x = o s → target x = target s) :
    (a.dist n).mean o target s = target s := by
  classical
  let cell := univ.filter fun x => o x = o s
  have pos : 0 < ∑ x ∈ cell, (a.dist n).mass x :=
    sum_pos (fun x _ => (a.dist n).pos x) ⟨s,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  unfold Law.mean
  apply (div_eq_iff pos.ne').mpr
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [h x (mem_filter.mp hx).2,mul_comm]

/-- After the final missing address, every compatible target is identical. -/
theorem revealed (k : ℕ) (s : State n) (h : t.complete k s) :
    (t.process a).M k s = target s := by
  apply fixed_cell a (t.history k ∘ fine)
  intro x hx
  have e : s.1 = x.1 := funext fun i =>
    t.agree k (fine s) (fine x) hx.symm (some i) (h i)
  simp [target,e]

/-- Continuation is chosen from paid data alone. -/
theorem predictable : (t.process a).Predictable (live (t.count ∘ fine)) :=
  fun k x y => t.active k (fine x) (fine y)

/-- A stopped prefix never changes its posterior. -/
theorem padded (k : ℕ) (s : State n) (h : t.count (fine s) ≤ k) :
    (t.process a).M (k+1) s = (t.process a).M k s := by
  have cell (j : ℕ) (b : t.count (fine s) ≤ j) (x : State n) :
      t.history j (fine x) = t.history j (fine s) ↔ t.logbook (fine x) = t.logbook (fine s) :=
    ⟨fun e => (t.halt j _ _ b e.symm).1.symm,fun e => congrArg (List.take j) e⟩
  simp only [process,Law.mean,Function.comp_apply,cell k h,cell (k+1) (by omega)]

end Incidence.Transcript.Parity.Tree
