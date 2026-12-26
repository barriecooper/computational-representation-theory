module

public import CRT.Representations.Feedback.TreeSolve

/-!
# Finite saturation of charged runner orbits
Follow every successful letter until the set stabilizes. No equality
test on charges is needed.

Start with reach_iff for exact endpoint enumeration and compatible_iff for the Boolean
overlap test. Use lookup_eq only with a coherent start and an enumerated endpoint over
the requested state.
-/

@[expose] public section
namespace Incidence.ChargedRunner
variable {S T L O C : Type} [Fintype S] [DecidableEq S] [Fintype L]
  [AddMonoid C] (P : ChargedRunner S L O C)

/-- Keep the current states and add every successor of a successful letter. Rejected
letters contribute no endpoint. -/
def grow (a : Finset S) := a ∪ Finset.univ.filter fun z =>
  ∃ y ∈ a, ∃ l : L, (P.step y l).map Prod.snd = some z

/-- States accumulated from the singleton start after a fixed number of simultaneous
growth rounds, including earlier discoveries. -/
def stage (x : S) : ℕ → Finset S
  | 0 => {x}
  | n+1 => P.grow (stage x n)

/-- Run one round per carrier state. The fixed bound terminates even for cycles and
does not require a supplied path length. -/
def reach (x : S) := P.stage x (Fintype.card S)

omit [AddMonoid C] in
/-- At the carrier-size bound another round adds nothing. Each earlier nonstationary
round strictly increased the set size. -/
theorem stable (x : S) : P.grow (P.reach x) = P.reach x := by
  have h (n : ℕ) : P.grow (P.stage x n) = P.stage x n ∨ n < (P.stage x n).card := by
    induction n with
    | zero => simp [stage]
    | succ n ih =>
      rcases ih with e|e
      · left; rw [stage,e,e]
      by_cases k : P.grow (P.stage x n) = P.stage x n
      · left; rw [stage,k,k]
      right
      rw [stage]
      have lt : P.stage x n ⊂ P.grow (P.stage x n) :=
        ⟨Finset.subset_union_left,fun f => k (Finset.Subset.antisymm f Finset.subset_union_left)⟩
      exact lt_of_le_of_lt e (Finset.card_lt_card lt)
  exact (h _).resolve_right (not_lt.mpr (Finset.card_le_univ _))

/-- The finite table contains exactly endpoints of successful words with some
accumulated charge. The table forgets the amount and the path. -/
theorem reach_iff (x z : S) : z ∈ P.reach x ↔ z ∈ P.orbit x := by
  constructor
  · unfold reach
    generalize Fintype.card S = n
    induction n generalizing z with
    | zero => simp [stage]; rintro rfl; exact self _
    | succ n ih =>
      simp only [stage,grow,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
      rintro (h|⟨y,m,l,e⟩)
      · exact ih _ h
      cases g : P.step y l with
      | none => simp [g] at e
      | some p =>
        obtain ⟨c,t⟩ := p
        simp [g] at e
        subst t
        exact extend (ih _ m) g
  · rintro ⟨w,c,e⟩
    have start (n) : x ∈ P.stage x n := by
      induction n with
      | zero => simp [stage]
      | succ n ih => exact Finset.mem_union_left _ ih
    suffices a : ∀ y ∈ P.reach x, ∀ b, P.follow y w = some (b,z) → z ∈ P.reach x from
      a x (start _) c e
    clear e
    induction w with
    | nil =>
      intro y m b h
      simp [follow] at h
      exact h.2 ▸ m
    | cons l w ih =>
      intro y m b h
      rw [follow] at h
      cases g : P.step y l with
      | none => simp [g] at h
      | some p =>
        obtain ⟨a,t⟩ := p
        have k : t ∈ P.reach x := by
          rw [← P.stable x]
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,y,m,l,by simp [g]⟩)
        cases u : P.follow t w with
        | none => simp [g,u] at h
        | some q =>
          obtain ⟨d,v⟩ := q
          simp [g,u] at h
          exact ih t k d (h.2 ▸ u)

variable [DecidableEq T] (f : S → T)

/-- Compare all pairs of reachable endpoints. Equal projections must name the same
concrete state, even for two words from one start. -/
def compatible (x y : S) : Bool := decide
  (∀ u ∈ P.reach x, ∀ v ∈ P.reach y, f u = f v → u = v)

/-- The executable pair test decides full CompatibleStarts, including path conflicts
within a single orbit when the starts coincide. -/
theorem compatible_iff (x y : S) :
    P.compatible f x y = true ↔ P.CompatibleStarts f x y := by
  simp [compatible,CompatibleStarts,reach_iff]

/-- The supplied list fixes the order and may include duplicates. -/
def lookup (xs : List S) (x : S) (t : T) : S :=
  let a := P.reach x
  xs.foldr (fun u z => if u ∈ a ∧ f u = t then u else z) x

/-- A listed reachable endpoint is returned at its projection when the start is self-
compatible. Agreement makes the result independent of lookup order there. -/
theorem lookup_eq (xs : List S) (x : S) (t : T) (u : S) (m : u ∈ xs)
    (hu : u ∈ P.orbit x) (p : f u = t) (k : P.CompatibleStarts f x x) :
    P.lookup f xs x t = u := by
  unfold lookup
  induction xs with
  | nil => simp at m
  | cons v xs ih =>
    simp only [List.foldr_cons,reach_iff]
    split
    · rename_i h
      exact k _ ((P.reach_iff _ _).mp h.1) _ hu (h.2.trans p.symm)
    · rename_i h
      exact ih ((List.mem_cons.mp m).resolve_left (by rintro rfl; exact h ⟨(P.reach_iff _ _).mpr hu,p⟩))

end Incidence.ChargedRunner
