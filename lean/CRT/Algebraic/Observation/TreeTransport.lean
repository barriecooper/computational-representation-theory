module

public import CRT.Algebraic.Observation.PairCompletion

/-!
# Fixed witness transport

A parent contains the entire previously seen part of its child.
One change of frame on that overlap then aligns the whole child.
The group may, for example, be the orthogonal group of an ambient form.
-/

@[expose] public section
namespace Incidence.Radial
variable {I X : Type} (G : Type) [Group G] [MulAction G X]
  (B : ℕ → Set I) (p : ℕ → ℕ) (f : ℕ → I → X)

/-- In the first N bags each nonroot bag meets its predecessors
only along the intersection with its designated earlier parent. -/
def Running (N : ℕ) : Prop :=
  ∀ j < N, 0 < j → p j < j ∧ ∀ i < j, ∀ x ∈ B i, x ∈ B j → x ∈ B (p j)

/-- Each fixed child witness can be carried to its parent's frame
by one group element on the whole separator. -/
def Aligned (N : ℕ) : Prop :=
  ∀ j < N, 0 < j → ∃ g : G, ∀ x ∈ B j, x ∈ B (p j) → g • f j x = f (p j) x

/-- A single assignment realizes all given local witnesses up to
changes of frame exactly when the parent transports exist. -/
theorem treeTransport {N : ℕ} (run : Running B p N) :
    (∃ F : I → X, ∀ j < N, ∃ g : G, ∀ x ∈ B j, g • f j x = F x) ↔
      Aligned G B p f N := by
  classical
  constructor
  · rintro ⟨F,h⟩ j hj pos
    obtain ⟨u,hu⟩ := h j hj
    obtain ⟨v,hv⟩ := h (p j) ((run j hj pos).1.trans hj)
    refine ⟨v⁻¹ * u,fun x a b => ?_⟩
    rw [mul_smul,hu x a,← hv x b,inv_smul_smul]
  intro edges
  induction N with
  | zero => exact ⟨f 0,by simp⟩
  | succ n ih =>
    obtain ⟨F,h⟩ := ih (fun j hj => run j (Nat.lt_succ_of_lt hj))
      (fun j hj => edges j (Nat.lt_succ_of_lt hj))
    have step : ∃ g : G, ∀ i < n, ∀ x ∈ B i, x ∈ B n → g • f n x = F x := by
      by_cases pos : 0 < n
      · obtain ⟨lt,sub⟩ := run n (Nat.lt_succ_self n) pos
        obtain ⟨v,hv⟩ := h (p n) lt
        obtain ⟨u,hu⟩ := edges n (Nat.lt_succ_self n) pos
        refine ⟨v * u,fun i hi x a b => ?_⟩
        have c := sub i hi x a b
        rw [mul_smul,hu x b c,hv x c]
      exact ⟨1,fun i hi => by omega⟩
    obtain ⟨g,hg⟩ := step
    refine ⟨fun x => if x ∈ B n then g • f n x else F x, ?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
    · obtain ⟨u,hu⟩ := h i lt
      refine ⟨u,fun x a => ?_⟩
      rw [hu x a]
      dsimp only
      split
      · exact (hg i lt x a ‹_›).symm
      rfl
    exact ⟨g,fun x a => by simp [a]⟩

end Incidence.Radial
