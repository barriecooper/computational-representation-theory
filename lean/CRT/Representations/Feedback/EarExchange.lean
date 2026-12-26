module

public import CRT.Representations.Feedback.ExactTree

/-!
# Arbitrary ear removal

Forget orientation and allow any parent when asking whether a join
tree exists. The exchange theorem works on sets, without finiteness.
In the mutual ear case relabel the earlier copy by its replacement.
-/

@[expose] public section
namespace Incidence.Ears
variable {I T : Type} {R : I → Set T} {J : Set I} {i j : I}

/-- An ear j can pass every shared state to parent i. -/
def Ear (R : I → Set T) (J : Set I) (j i : I) :=
  ∀ l ∈ J, l ≠ j → ∀ t ∈ R l, t ∈ R j → t ∈ R i

/-- Existence with no restriction on the available attachment links. -/
abbrev Possible (R : I → Set T) (J : Set I) :=
  Tables.Tree R (fun _ _ => True) J

/-- A witnessing attachment order remains valid with all links available. -/
theorem forget {e : I → I → Prop} (h : Tables.Tree R e J) : Possible R J := by
  induction h with
  | root => exact .root _
  | attach _ m f _ a ih => exact .attach ih m f trivial a

private theorem rename (h : Possible R J) (f : I → I)
    (inj : Set.InjOn f J)
    (same : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → ∀ t,
      (t ∈ R (f a) ∧ t ∈ R (f b)) ↔ (t ∈ R a ∧ t ∈ R b)) :
    Possible R (f '' J) := by
  induction h with
  | root => rw [Set.image_singleton]; exact .root _
  | @attach A p x prev old fresh _ run ih =>
    rw [Set.image_insert_eq]
    refine .attach (ih (inj.mono (Set.subset_insert _ _))
      (fun a m b n => same a (.inr m) b (.inr n))) ⟨p,old,rfl⟩ ?_ trivial ?_
    · rintro ⟨a,m,e⟩
      exact fresh (inj (.inr m) (.inl rfl) e ▸ m)
    rintro _ ⟨a,m,rfl⟩ t u v
    have ne (b) (n : b ∈ A) : b ≠ x := by rintro rfl; contradiction
    have pair := (same a (.inr m) x (.inl rfl) (ne a m) t).mp ⟨u,v⟩
    exact ((same p (.inr old) x (.inl rfl) (ne p old) t).mpr
      ⟨run a m t pair.1 pair.2,pair.2⟩).1

private theorem swap (h : Possible R J) (m : j ∈ J) (n : i ∉ J)
    (a : Ear R (insert i J) j i)
    (b : ∀ l ∈ J, ∀ t ∈ R l, t ∈ R i → t ∈ R j) :
    Possible R (insert i J \ {j}) := by
  classical
  let f := fun x => if x = j then i else x
  have eq : f '' J = insert i J \ {j} := by
    ext x
    simp only [Set.mem_image,Set.mem_sdiff,Set.mem_singleton_iff,Set.mem_insert_iff,f]
    grind
  rw [← eq]
  apply rename h
  · intro x u y v e
    unfold f at e
    grind
  intro x u y v ne t
  have ax := a x (.inr u)
  have ay := a y (.inr v)
  have bx := b x u t
  have by' := b y v t
  unfold f
  grind

/-- Deleting any eligible ear preserves existence, regardless of the
witness's original root or the algorithm's choice of parent. -/
theorem exchange (h : Possible R J) (m : j ∈ J) (n : i ∈ J)
    (ne : j ≠ i) (a : Ear R J j i) : Possible R (J \ {j}) := by
  induction h generalizing i j with
  | root => simp_all
  | @attach A p x prev old fresh _ run ih =>
    by_cases e : j = x
    · subst j
      rwa [Set.insert_sdiff_self_of_notMem fresh]
    have jm : j ∈ A := (Set.mem_insert_iff.mp m).resolve_left e
    by_cases d : i = x
    · subst i
      by_cases z : p = j
      · subst p; exact swap prev jm fresh a run
      rw [Set.insert_sdiff_of_notMem A (show x ∉ ({j} : Set I) from Ne.symm e)]
      refine .attach (ih jm old (Ne.symm z) ?_) ⟨old,z⟩ (fun q => fresh q.1) trivial
        (fun l q => run l q.1)
      exact fun l q w t u v => run l q t u (a l (.inr q) w t u v)
    have im : i ∈ A := (Set.mem_insert_iff.mp n).resolve_left d
    have sub := ih jm im ne (fun l q => a l (.inr q))
    rw [Set.insert_sdiff_of_notMem A (show x ∉ ({j} : Set I) from Ne.symm e)]
    by_cases z : p = j
    · subst p
      refine .attach sub ⟨im,Ne.symm ne⟩ (fun q => fresh q.1) trivial ?_
      exact fun l q t u v => a l (.inr q.1) q.2 t u (run l q.1 t u v)
    exact .attach sub ⟨old,z⟩ (fun q => fresh q.1) trivial (fun l q => run l q.1)

end Incidence.Ears
