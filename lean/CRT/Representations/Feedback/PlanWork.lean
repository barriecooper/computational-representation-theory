module

public import CRT.Representations.Feedback.PlannedPurchase

/-!
# Planning passes and unpruned scans
Count entries submitted to the cut filter and graft calls. Separately,
when every cross-label pair passes, the solver exhausts its budget.
-/

@[expose] public section
namespace Incidence.Prim
open Join ChargedRunner
variable {I A S T L O C : Type} [DecidableEq I]

/-- Instrument the recursion with cut-filter input lengths and grafts. -/
def measured (ids : List I) (w : I × I → Value) :
    ℕ → Finset I → Shape I → Shape I × ℕ × ℕ
  | 0,_,s => (s,0,0)
  | k+1,J,s =>
    let probes := (ids ×ˢ ids).length
    match pick ids w J with
    | none => (s,probes,0)
    | some (i,j) =>
      let z := measured ids w k (insert j J) (Ears.graft i j s)
      (z.1,probes+z.2.1,z.2.2+1)

/-- Each round filters at most one full square and grafts at most once. -/
theorem passes (ids : List I) (w : I × I → Value) (k : ℕ) (J : Finset I) (s : Shape I) :
    (measured ids w k J s).1 = grow ids w k J s ∧
    (measured ids w k J s).2.1 ≤ k * (ids.length * ids.length) ∧
    (measured ids w k J s).2.2 ≤ k := by
  induction k generalizing J s with
  | zero => simp [measured,grow]
  | succ k ih =>
    simp only [measured,grow,List.length_product,Nat.succ_mul]
    cases h : pick ids w J with
    | none => simp
    | some p =>
      obtain ⟨i,j⟩ := p
      obtain ⟨a,b,c⟩ := ih (insert j J) (Ears.graft i j s)
      exact ⟨a,by dsimp;omega,by dsimp;omega⟩

/-- Sufficient conditions for the guaranteed budget to be attained. -/
structure Unpruned (d : Input I A) : Prop where
  /-- A surviving local candidate everywhere. -/
  positive : ∀ i, 0 < (d.rows i).length
  /-- No cross-label disagreement. -/
  pass : ∀ i j, i ≠ j → ∀ x ∈ d.rows i, ∀ y ∈ d.rows j, d.test i j x y = true

private theorem retains {X Y : Type} (f : X → Option Y) (xs : List X)
    (h : ∀ x ∈ xs, (f x).isSome) : (xs.filterMap f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨y,e⟩ := Option.isSome_iff_exists.mp (h x (by simp))
    simp [e,ih (fun z m => h z (by simp [m]))]

/-- Every boundary occurrence survives and every pair in the budget is tried. -/
theorem attained (d : Input I A) (h : Unpruned d) (s : Shape I) (u : distinct s) :
    (run d s).1.length = (d.rows (root s)).length ∧ (run d s).2 = budget d s := by
  induction s with
  | tip => simp [run,budget,root]
  | join l r a b =>
    obtain ⟨hl,hr,dis⟩ := u
    obtain ⟨al,bl⟩ := a hl
    obtain ⟨ar,br⟩ := b hr
    have pos := h.positive (root r)
    rw [← ar] at pos
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
    have k (x) (hx : x ∈ (run d l).1) : y ∈ choices d l r (run d r).1 x := by
      refine List.mem_filter.mpr ⟨hy,h.pass _ _ ?_ _
        ((sound d l hl x hx).1.1 _ (inside l)) _ ((sound d r hr y hy).1.1 _ (inside r))⟩
      intro eq
      exact Finset.disjoint_left.mp dis (inside l) (eq.symm ▸ inside r)
    simp only [run,budget,root,bl,br,al,ar,and_true]
    rw [← al]
    apply retains
    intro x hx
    obtain ⟨z,e,_⟩ := found (k x hx)
    simp [e]

end Incidence.Prim
