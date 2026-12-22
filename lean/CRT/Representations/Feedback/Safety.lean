module

public import Mathlib.Data.Fintype.Prod

/-!
# Executable finite safety games

The environment moves first. Each listed response carries both an action
and its successor. Start with `survival` for finite strategies, `fixed`
for the iteration bound and `indefinite` for arbitrary causal service.
-/

@[expose] public section
namespace Incidence

/-- A complete finite arena. Membership in a response row defines legality.
Empty rows reject. Repeated inputs or responses do not affect the game. -/
structure Safety (S I A : Type) where
  states : Finset S
  inputs : List I
  covers : ∀ s, s ∈ states
  reads : ∀ i, i ∈ inputs
  row : S → I → List (A × S)

namespace Safety
variable {S I A : Type} [DecidableEq S] (G : Safety S I A)

/-- Keep states with at least one safe response for each current input. -/
def pre (W : Finset S) := G.states.filter fun s =>
  G.inputs.all fun i => (G.row s i).any fun r => decide (r.2 ∈ W)

/-- Exact interpretation of both executable scans. -/
theorem step (s : S) (W : Finset S) :
    s ∈ G.pre W ↔ ∀ i, ∃ r ∈ G.row s i, r.2 ∈ W := by
  simp only [pre,Finset.mem_filter,G.covers,true_and,List.all_eq_true,List.any_eq_true,
    decide_eq_true_eq,G.reads,true_implies]

/-- Growing the target enlarges the predecessor. -/
theorem mono {U W : Finset S} (h : U ⊆ W) : G.pre U ⊆ G.pre W := by
  intro s e
  apply (G.step s W).mpr
  intro i
  obtain ⟨r,a,b⟩ := (G.step s U).mp e i
  exact ⟨r,a,h b⟩

/-- Zero ticks demand no response. Each further round tests all inputs. -/
def live : ℕ → Finset S
  | 0 => G.states
  | n+1 => G.pre (live n)

/-- Exact one-round unfolding. -/
theorem succ (n : ℕ) (s : S) : s ∈ G.live (n+1) ↔
    ∀ i, ∃ r ∈ G.row s i, r.2 ∈ G.live n := G.step _ _

/-- Once removed, a state cannot reappear. -/
theorem down (n : ℕ) : G.live (n+1) ⊆ G.live n := by
  induction n with
  | zero => exact fun _ _ => G.covers _
  | succ n ih => exact G.mono ih

/-- Longer survival implies shorter survival. -/
theorem shorter {m n : ℕ} (h : m ≤ n) : G.live n ⊆ G.live m := by
  induction h with
  | refl => exact fun _ e => e
  | step _ ih => exact fun _ e => ih (G.down _ e)

private theorem progress (n : ℕ) :
    G.live (n+1) = G.live n ∨ (G.live n).card + n ≤ G.states.card := by
  induction n with
  | zero => exact .inr (by simp [live])
  | succ n ih =>
    by_cases h : G.live (n+1) = G.live n
    · exact .inl (congrArg G.pre h)
    have := Finset.card_lt_card (show G.live (n+1) ⊂ G.live n from
      ⟨G.down n,fun e => h (Finset.Subset.antisymm (G.down n) e)⟩)
    have := ih.resolve_left h
    right; omega

/-- Cache this region once before serving requests. -/
def win := G.live G.states.card

/-- At most one strict decrease per state. The next round checks equality. -/
theorem fixed : G.pre G.win = G.win := by
  let n := G.states.card
  rcases G.progress n with h | h
  · exact h
  by_contra e
  have := Finset.card_lt_card (show G.live (n+1) ⊂ G.live n from
    ⟨G.down n,fun a => e (Finset.Subset.antisymm (G.down n) a)⟩)
  unfold n at *
  omega

/-- Postfixed sets are contained in every approximant. -/
theorem invariant {U : Finset S} (h : U ⊆ G.pre U) (n : ℕ) : U ⊆ G.live n := by
  induction n with
  | zero => exact fun _ _ => G.covers _
  | succ n ih => exact fun _ e => G.mono ih (h e)

/-- The computed region contains every invariant region. -/
theorem greatest {U : Finset S} (h : U ⊆ G.pre U) : U ⊆ G.win := G.invariant h _

/-- Uniform continuation function on past inputs and the current input. -/
abbrev Rule (S I A : Type) := List I → I → Option (A × S)

/-- Service with one choice per prefix. The residual rule remembers the
current input, so no future word is available when choosing a response. -/
def Serves (p : Rule S I A) (s : S) : ℕ → Prop
  | 0 => True
  | n+1 => ∀ i, ∃ r ∈ G.row s i, p [] i = some r ∧
      Serves (fun w => p (i::w)) r.2 n

/-- A history-dependent strategy cannot beat the finite test. -/
theorem necessary {p : Rule S I A} {s : S} {n : ℕ} (h : G.Serves p s n) :
    s ∈ G.live n := by
  induction n generalizing p s with
  | zero => exact G.covers _
  | succ n ih =>
    apply (G.succ _ _).mpr
    intro i
    obtain ⟨r,a,_,b⟩ := h i
    exact ⟨r,a,ih b⟩

/-- Search a row for the first response reaching the supplied region. -/
def pick (W : Finset S) (s : S) (i : I) :=
  (G.row s i).find? fun r => decide (r.2 ∈ W)

/-- The actual return value is legal and has a successor in the target. -/
theorem picked {W : Finset S} {s : S} (h : s ∈ G.pre W) (i : I) :
    ∃ r ∈ G.row s i, G.pick W s i = some r ∧ r.2 ∈ W := by
  obtain ⟨r,a,b⟩ := (G.step _ _).mp h i
  unfold pick
  cases e : (G.row s i).find? (fun r => decide (r.2 ∈ W)) with
  | none => exact False.elim (List.find?_eq_none.mp e r a (decide_eq_true b))
  | some t => exact ⟨t,List.mem_of_find?_eq_some e,rfl,by have u := List.find?_some e; simpa using u⟩

/-- Replay a state selector on the observed prefix from the given state. -/
def play (f : S → I → Option (A × S)) (s : S) : Rule S I A
  | [], i => f s i
  | j::w, i => (f s j).bind fun r => play f r.2 w i

/-- Any selector closed on the winning region gives indefinite service. -/
theorem service (f : S → I → Option (A × S))
    (ok : ∀ s ∈ G.win, ∀ i, ∃ r ∈ G.row s i, f s i = some r ∧ r.2 ∈ G.win)
    {s : S} (h : s ∈ G.win) (n : ℕ) : G.Serves (play f s) s n := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    intro i
    obtain ⟨r,a,e,b⟩ := ok _ h i
    refine ⟨r,a,e,?_⟩
    have g : (fun w => play f s (i::w)) = play f r.2 := by
      funext w j; simp [play,e]
    rw [g]; exact ih b

/-- The first successful row entry implements a positional winning policy. -/
theorem selected {s : S} (h : s ∈ G.win) (i : I) :
    ∃ r ∈ G.row s i, G.pick G.win s i = some r ∧ r.2 ∈ G.win :=
  G.picked (by rw [G.fixed]; exact h) i

/-- Equality with indefinite causal service, allowing arbitrary memory. -/
theorem indefinite (s : S) : s ∈ G.win ↔ ∃ p, ∀ n, G.Serves p s n :=
  ⟨fun h => ⟨_,G.service (G.pick G.win) (fun _ a => G.selected a) h⟩,
   fun ⟨_,h⟩ => G.necessary (h _)⟩

/-- Finite strategies can depend on the remaining depth. -/
theorem survival (n : ℕ) (s : S) : s ∈ G.live n ↔ ∃ p, G.Serves p s n := by
  refine ⟨?_,fun ⟨_,h⟩ => G.necessary h⟩
  induction n generalizing s with
  | zero => exact fun _ => ⟨fun _ _ => none,trivial⟩
  | succ n ih =>
    intro h
    have g (i : I) : ∃ p : Rule S I A, ∃ r ∈ G.row s i,
        G.pick (G.live n) s i = some r ∧ G.Serves p r.2 n := by
      obtain ⟨r,a,e,b⟩ := G.picked (W := G.live n) h i
      obtain ⟨p,u⟩ := ih _ b
      exact ⟨p,r,a,e,u⟩
    let p : Rule S I A := fun w => match w with
      | [] => G.pick (G.live n) s
      | i::v => Classical.choose (g i) v
    exact ⟨p,fun i => Classical.choose_spec (g i)⟩

/-- First input admitting no response into the target. -/
def challenge (W : Finset S) (s : S) :=
  G.inputs.find? fun i => !((G.row s i).any fun r => decide (r.2 ∈ W))

/-- Search depths in increasing order and keep the earliest failure. -/
def reject (s : S) : ℕ → Option (ℕ × I)
  | 0 => none
  | n+1 => (reject s n).orElse fun _ => (G.challenge (G.live n) s).map (n+1, ·)

/-- A rank d+1 witnesses d successful ticks and a forcing input at
which every response fails within d more ticks. -/
def Forced (s : S) (d : ℕ) (i : I) :=
  s ∈ G.live d ∧ ∀ r ∈ G.row s i, r.2 ∉ G.live d

/-- The returned rank is sharp, including a missing first move. -/
theorem verdict (s : S) (n : ℕ) :
    match G.reject s n with
    | none => s ∈ G.live n
    | some (k,i) => ∃ d, k = d+1 ∧ k ≤ n ∧ G.Forced s d i := by
  induction n with
  | zero => exact G.covers _
  | succ n ih =>
    rw [reject]
    cases e : G.reject s n with
    | some p =>
      rw [e] at ih
      obtain ⟨d,u,v,w⟩ := ih
      exact ⟨d,u,Nat.le_succ_of_le v,w⟩
    | none =>
      rw [e] at ih
      cases f : G.challenge (G.live n) s with
      | none =>
        apply (G.succ n s).mpr
        intro i
        have h := List.find?_eq_none.mp f i (G.reads i)
        simpa [List.any_eq_true] using h
      | some i =>
        refine ⟨n,rfl,le_rfl,ih,?_⟩
        have h := List.find?_some f
        simpa [List.any_eq_false] using h

/-- A forcing certificate rules out survival one tick longer. -/
theorem failure {s : S} {d : ℕ} {i : I} (h : G.Forced s d i) :
    s ∉ G.live (d+1) := by
  intro e
  obtain ⟨r,a,b⟩ := (G.succ d s).mp e i
  exact h.2 r a b

/-- Executable adversarial certificate, or none on the winning region. -/
def counter (s : S) := G.reject s G.states.card

/-- Rejection is complete and identifies the exact maximal horizon. -/
theorem rejected {s : S} (h : s ∉ G.win) :
    ∃ d i, G.counter s = some (d+1,i) ∧ G.Forced s d i := by
  have v := G.verdict s G.states.card
  unfold counter
  cases e : G.reject s G.states.card with
  | none => rw [e] at v; exact (h v).elim
  | some p =>
    rw [e] at v
    obtain ⟨d,u,_,w⟩ := v
    exact ⟨d,p.2,Prod.ext u rfl |> congrArg some,w⟩

/-- Each branch of the adversary descends in the reported rank. -/
theorem smaller {s : S} {d : ℕ} {i : I} (h : G.Forced s d i)
    {r : A × S} (a : r ∈ G.row s i) :
    ∃ m j, G.counter r.2 = some (m+1,j) ∧ m < d := by
  have u := h.2 r a
  have v : r.2 ∉ G.win := fun w => u (G.invariant (by rw [G.fixed]) d w)
  obtain ⟨m,j,e,g⟩ := G.rejected v
  exact ⟨m,j,e,lt_of_not_ge fun l => u (G.shorter l g.1)⟩

/-- The executable answer is positive exactly when no counter is found. -/
theorem accepted (s : S) : G.counter s = none ↔ s ∈ G.win := by
  have v := G.verdict s G.states.card
  unfold counter
  cases e : G.reject s G.states.card with
  | none => rw [e] at v; exact iff_of_true rfl v
  | some p =>
    rw [e] at v
    obtain ⟨d,u,l,h⟩ := v
    exact iff_of_false (by simp) (fun w => G.failure h (G.shorter (u ▸ l) w))

/-- The certificate's depth is the first impossible tick count, even
against causal implementations remembering the entire past. -/
theorem sharp {s : S} {k : ℕ} {i : I} (e : G.counter s = some (k,i)) (n : ℕ) :
    (∃ p, G.Serves p s n) ↔ n < k := by
  have v := G.verdict s G.states.card
  unfold counter at e
  rw [e] at v
  obtain ⟨d,rfl,_,h⟩ := v
  rw [← G.survival]
  exact ⟨fun a => lt_of_not_ge fun l => G.failure h (G.shorter l a),
    fun l => G.shorter (Nat.le_of_lt_succ l) h.1⟩

end Safety
end Incidence
