module

public import CRT.Representations.Feedback.EarTrace

/-!
# Complete recognition and negative certificates

Use decision to interpret a checked trace. The terminal obstruction
excludes all original trees by exchange, even if a different priority
would have left different labels. No uniqueness claim is needed.
-/

@[expose] public section
namespace Incidence.Ears
open Join
variable {I T : Type} [DecidableEq I] {R : I → Set T} {xs : List I} {s : Trace I}

omit [DecidableEq I] in
private theorem finalLeaf {J : Set I} (p : Possible R J)
    (stuck : ∀ j ∈ J, ∀ i ∈ J, j ≠ i → ¬ Ear R J j i) : ∃ x, J = {x} := by
  cases p with
  | root i => exact ⟨i,rfl⟩
  | @attach A i j _ m n _ run =>
    exfalso
    apply stuck j (.inl rfl) i (.inr m) (by rintro rfl; contradiction)
    exact fun l q ne => run l ((Set.mem_insert_iff.mp q).resolve_left ne)

omit [DecidableEq I] in
private theorem terminal (nd : xs.Nodup)
    (stuck : ∀ j ∈ xs, ∀ i ∈ xs, j ≠ i → ¬ Ear R (labelsOf xs) j i)
    (h : Possible R (labelsOf xs)) : ∃ x, xs = [x] := by
  obtain ⟨x,e⟩ := finalLeaf h stuck
  have mem (i : I) : i ∈ xs ↔ i = x := Set.ext_iff.mp e i
  cases xs with
  | nil => simp at mem
  | cons y ys =>
    have a := (mem y).mp (by simp)
    subst y
    cases ys with
    | nil => exact ⟨_,rfl⟩
    | cons z zs =>
      have b := (mem z).mp (by simp)
      simp [b] at nd

/-- The residual can be checked pair by pair. Each distinct proposal
has a shared state and another remaining label witnessing its failure. -/
theorem obstruction (h : Legal R xs s) :
    ∀ j ∈ residual s, ∀ i ∈ residual s, j ≠ i →
      ∃ l ∈ residual s, l ≠ j ∧ ∃ t ∈ R l, t ∈ R j ∧ t ∉ R i := by
  induction h with
  | drop _ _ _ _ _ ih => exact ih
  | stop _ stuck =>
    intro j m i p ne
    have a := stuck j m i p ne
    unfold Ear at a
    push Not at a
    exact a

/-- On success, all actual links form a supporting tree. On failure
no attachment order with any orientation could have succeeded. -/
theorem decision (h : Legal R xs s) :
    match rebuild s with
    | none => ¬ Possible R (labelsOf xs)
    | some q => Certified R (labelsOf xs) q := by
  induction h with
  | @stop ys nd stuck =>
    by_cases k : ∃ x, ys = [x]
    · obtain ⟨x,rfl⟩ := k
      have e : labelsOf [x] = {x} := by ext; simp [labelsOf]
      rw [e]; exact single R x
    have a : rebuild (.stop ys) = none := by
      cases ys with
      | nil => rfl
      | cons x zs => cases zs <;> simp_all [rebuild]
    rw [a]
    exact fun p => k (terminal nd stuck p)
  | @drop ys j i t m p ne a _ ih =>
    have eq : labelsOf (rest ys j) = labelsOf ys \ {j} := by
      ext; simp [labelsOf,rest]
    rw [rebuild]
    cases e : rebuild t with
    | none =>
      rw [e,eq] at ih
      exact fun z => ih (exchange z m p ne a)
    | some q =>
      rw [e,eq] at ih
      have back : insert j (labelsOf ys \ {j}) = labelsOf ys :=
        Set.insert_sdiff_self_of_mem m
      have c := restore ih (i := i) (j := j) ⟨p,Ne.symm ne⟩ (by simp)
        (fun l k => a l k.1 k.2)
      rw [back] at c
      exact c

/-- The positive and negative branches decide existence exactly. -/
theorem failure (h : Legal R xs s) :
    rebuild s = none ↔ ¬ Possible R (labelsOf xs) := by
  have a := decision h
  cases e : rebuild s <;> rw [e] at a
  · exact iff_of_true rfl a
  exact iff_of_false (by simp) (not_not.mpr (forget a.running))

end Incidence.Ears
