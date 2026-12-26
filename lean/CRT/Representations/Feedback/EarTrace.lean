module

public import CRT.Representations.Feedback.EarGraft
public import CRT.Representations.Feedback.EarProbe

/-!
# Certified ear traces

Use recognise on duplicate-free labels and a complete state enumeration.
A singleton residual gives a traversal. Otherwise the logged deletions
lead to a residual with a local obstruction for every distinct pair.
-/

@[expose] public section
namespace Incidence.Ears
open Join
variable {I T : Type}

/-- Keep all deletion choices, including those preceding failure. -/
inductive Trace (I : Type) where
  /-- Labels still present when no more deletions were possible. -/
  | stop (xs : List I)
  /-- Deleted label and chosen parent in chronological order. -/
  | drop (j i : I) (tail : Trace I)

/-- The terminal list, for checking the negative certificate. -/
def residual : Trace I → List I
  | .stop xs => xs
  | .drop _ _ s => residual s

variable [DecidableEq I]

/-- Restore tips in reverse deletion order. Empty input has no rooted tree. -/
def rebuild : Trace I → Option (Shape I)
  | .stop [x] => some (.tip x)
  | .stop _ => none
  | .drop j i s => (rebuild s).map (graft i j)

/-- Labels remaining after a deletion, in their original order. -/
def rest (xs : List I) (j : I) := xs.filter fun x => decide (x ≠ j)

/-- A checked trace can be replayed independently of the tie rule. -/
inductive Legal (R : I → Set T) : List I → Trace I → Prop where
  /-- Every distinct proposal has a blocking state. -/
  | stop {xs : List I} (nodup : xs.Nodup)
      (stuck : ∀ j ∈ xs, ∀ i ∈ xs, j ≠ i → ¬ Ear R (labelsOf xs) j i) :
      Legal R xs (.stop xs)
  /-- Each step shortens the current instance by one valid ear. -/
  | drop {xs : List I} {j i : I} {s : Trace I}
      (leaf : j ∈ xs) (parent : i ∈ xs) (ne : j ≠ i)
      (good : Ear R (labelsOf xs) j i) (tail : Legal R (rest xs j) s) :
      Legal R xs (.drop j i s)

variable (b : I → T → Bool) (ts : List T)

/-- Fuel bounds retries. A round tries ordered pairs until first success. -/
def peel : ℕ → List I → Trace I × ℕ
  | 0,xs => (.stop xs,0)
  | n+1,xs =>
    let round := seek (accepts b ts xs) (pairs xs)
    match round.1 with
    | none => (.stop xs,round.2)
    | some (j,i) =>
      let z := peel n (rest xs j)
      (.drop j i z.1,round.2 + z.2)

/-- Produce a certificate and its exact parent-probe count. -/
def recognise (xs : List I) := peel b ts xs.length xs

private theorem shorter {xs : List I} {j : I} (m : j ∈ xs) :
    (rest xs j).length < xs.length := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : x = j
    · subst x
      simp only [rest,List.filter_cons,ne_eq,not_true_eq_false,decide_false,
        Bool.false_eq_true,ite_false,List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    have a := ih ((List.mem_cons.mp m).resolve_left (Ne.symm h))
    simpa [rest,h] using a

private theorem rounds {R : I → Set T} (full : ∀ t, t ∈ ts)
    (ok : ∀ i t, b i t = true ↔ t ∈ R i)
    (n : ℕ) (xs : List I) (nd : xs.Nodup) (len : xs.length ≤ n) :
    Legal R xs (peel b ts n xs).1 ∧
    (peel b ts n xs).2 ≤ n * (xs.length * xs.length) := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := by simpa using len
    subst xs
    exact ⟨.stop nd (by simp),by simp [peel]⟩
  | succ n ih =>
    obtain ⟨bound,spec⟩ := seek_spec (accepts b ts xs) (pairs xs)
    rw [square] at bound
    rw [peel,Nat.succ_mul]
    dsimp only
    cases e : (seek (accepts b ts xs) (pairs xs)).1 with
    | none =>
      rw [e] at spec
      refine ⟨.stop nd ?_,by dsimp; omega⟩
      intro j m i p ne a
      exact spec (j,i) ((in_pairs _ _ _).mpr ⟨m,p⟩) ((accept_iff b ts full ok _ _ _).mpr ⟨ne,a⟩)
    | some z =>
      obtain ⟨j,i⟩ := z
      rw [e] at spec
      obtain ⟨m,p⟩ := (in_pairs _ _ _).mp spec.1
      obtain ⟨ne,a⟩ := (accept_iff b ts full ok _ _ _).mp spec.2
      have lt := shorter m
      obtain ⟨h,c⟩ := ih (rest xs j) (nd.filter _) (by omega)
      refine ⟨.drop m p ne a h,?_⟩
      have := c.trans (Nat.mul_le_mul_left n (Nat.mul_le_mul lt.le lt.le))
      dsimp
      omega

/-- Every logged step is legal. The cubic bound includes the last failed round. -/
theorem verified {R : I → Set T} (full : ∀ t, t ∈ ts)
    (ok : ∀ i t, b i t = true ↔ t ∈ R i) (xs : List I) (nd : xs.Nodup) :
    Legal R xs (recognise b ts xs).1 ∧
    (recognise b ts xs).2 ≤ xs.length * (xs.length * xs.length) :=
  rounds b ts full ok _ xs nd le_rfl

end Incidence.Ears
