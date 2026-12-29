module

public import CRT.Algebraic.Observation.ParitySensor

/-! # Adaptive coordinate access to a fine transcript

`Tree` charges the longest path and emits one of five codes. A path
may test the noise or revisit a bit. `fineBound` uses cancellation on
each realized branch before summing. `scan` gives the matching reader.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Parity
open Finset
variable {I : Type} {n : ℕ}

/-- The output alphabet. No transcript lookup is available at a leaf. -/
inductive Quote
  | zero
  | full (b : Bool)
  | half (b : Bool)

/-- Real estimate denoted by a fixed output code. -/
def Quote.value : Quote → ℝ
  | .zero => 0
  | .full b => sign b
  | .half b => sign b / 2

/-- A fixed binary tree, with arbitrary stopping and choice of later addresses. -/
inductive Tree (I : Type)
  | leaf (q : Quote)
  | ask (i : I) (yes no : Tree I)

/-- Worst-case read tariff over all paths, including repeated queries. -/
def Tree.depth : Tree I → ℕ
  | .leaf _ => 0
  | .ask _ l r => max l.depth r.depth + 1

/-- A query branches on one bit. All state dependence enters here. -/
def Tree.run : Tree I → (I → Bool) → ℝ
  | .leaf q, _ => q.value
  | .ask i l r, x => if x i then l.run x else r.run x

/-- Individual target coordinates are addressed by some i, noise by none. -/
def fine (s : State n) : Option (Fin n) → Bool
  | none => s.2
  | some i => s.1 i

/-- The fine transcript separates states, so the coarse bit and the
target both factor through it with unrestricted postprocessing. -/
theorem fine_injective : Function.Injective (@fine n) := by
  intro x y e
  exact Prod.ext (funext fun i => congrFun e (some i)) (congrFun e none)

-- w is a path weight depending only on previously tested coordinates
-- and possibly the noise. A new query exposes at most one further sign.
private theorem path (t : Tree (Option (Fin n))) (a : Finset (Fin n))
    (w : State n → ℝ) (small : t.depth + a.card < n)
    (fixed : ∀ i ∉ a, ∀ s, w (flip i false s) = w s) :
    ∑ s, w s * target s * t.run (fine s) = 0 := by
  induction t generalizing a w with
  | leaf q =>
    obtain ⟨i,_,h⟩ := exists_mem_notMem_of_card_lt_card
      (show a.card < (univ : Finset (Fin n)).card by rw [card_univ,Fintype.card_fin]; omega)
    apply cancel i false
    intro s
    rw [fixed i h,opposite,Tree.run,Tree.run]
    ring
  | ask j l r left right =>
    let b := match j with | none => a | some i => insert i a
    have size : b.card ≤ a.card + 1 := by
      cases j <;> simp [b,card_insert_le]
    have keep (i : Fin n) (hi : i ∉ b) (s : State n) :
        w (flip i false s) = w s ∧ fine (flip i false s) j = fine s j := by
      cases j with
      | none => exact ⟨fixed i hi s,rfl⟩
      | some k =>
        have d : i ≠ k ∧ i ∉ a := by simpa [b] using hi
        exact ⟨fixed i d.2 s,by simp [fine,flip,Ne.symm d.1]⟩
    rw [Tree.depth] at small
    have L := left b (fun s => if fine s j then w s else 0) (by omega)
      (fun i h s => by rw [(keep i h s).1,(keep i h s).2])
    have R := right b (fun s => if fine s j then 0 else w s) (by omega)
      (fun i h s => by rw [(keep i h s).1,(keep i h s).2])
    refine Eq.trans ?_ ((congrArg₂ (· + ·) L R).trans (add_zero _))
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    cases e : fine s j <;> simp [Tree.run,e]

/-- Below n reads every adaptive fine prediction is uncorrelated with
parity. In particular, its mean squared error is at least one. -/
theorem fineBound (t : Tree (Option (Fin n))) (h : t.depth < n) :
    1 ≤ (law n).risk target (t.run ∘ fine) := by
  have zero := path t ∅ (law n).mass (by simpa) (fun _ _ _ => rfl)
  have e : (law n).risk target (t.run ∘ fine) =
      (law n).risk target 0 + (law n).risk 0 (t.run ∘ fine) -
      2 * ∑ s, (law n).mass s * target s * t.run (fine s) := by
    simp only [Law.risk,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    simp only [Function.comp_apply,Pi.zero_apply]
    ring
  rw [e,zero,mul_zero,sub_zero,blindRisk]
  exact le_add_of_nonneg_right ((law n).nonneg _ _)

/-- Zero reads never beat abstention for a nonempty target. -/
theorem constantBound (hn : 0 < n) (q : Quote) :
    1 ≤ (law n).risk target (fun _ => q.value) :=
  fineBound (.leaf q) hn

/-- A sign already carried by the branch may be multiplied with any
remaining subset of coordinates without an extra query. -/
theorem partialScan (a : Finset (Fin n)) (z : ℝ) (hz : z^2 = 1) :
    ∃ t : Tree (Option (Fin n)), t.depth = a.card ∧
      ∀ s : State n, t.run (fine s) = z * ∏ i ∈ a, sign (s.1 i) := by
  induction a using Finset.induction_on generalizing z with
  | empty =>
    exact ⟨.leaf (.full (bit z)),rfl,fun _ => by simp [Tree.run,Quote.value,decode hz]⟩
  | @insert i a hi ih =>
    obtain ⟨l,d,e⟩ := ih (-z) (by rw [neg_sq,hz])
    obtain ⟨r,g,h⟩ := ih z hz
    refine ⟨.ask (some i) l r,by rw [Tree.depth,d,g,max_self,card_insert_of_notMem hi],?_⟩
    intro s
    rw [prod_insert hi,Tree.run,e,h]
    cases k : s.1 i <;> simp [fine,k,sign]

/-- Reading each target coordinate once suffices, using only the two
full sign codes at the leaves. The noise coordinate is unnecessary. -/
theorem scan (n : ℕ) : ∃ t : Tree (Option (Fin n)), t.depth = n ∧ t.run ∘ fine = target := by
  obtain ⟨t,d,e⟩ := partialScan (univ : Finset (Fin n)) 1 (by norm_num)
  exact ⟨t,by simpa using d,funext fun s => by simpa [target] using e s⟩

end Incidence.Transcript.Parity
