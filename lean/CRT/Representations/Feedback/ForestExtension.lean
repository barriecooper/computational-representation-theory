module

public import CRT.Representations.Feedback.Discover

/-!
# Extending width-one tests to a spanning tree

Process bags in running-intersection order. A new two-position bag
with two old positions repeats an existing pair. Otherwise add fresh
positions as leaves, using arbitrary component links when necessary.
-/

@[expose] public section
namespace Incidence.Ears
open ChargedRunner
variable {I B T L O C : Type}

private def span (bag : B → List I) (J : Set B) : Set I :=
  {i | ∃ b ∈ J, i ∈ bag b}

private def Near (e : I → I → Prop) (x y : I) := x = y ∨ e x y ∨ e y x

private def Built (U : Set I) (f : I → I → Prop) :=
  U = ∅ ∨ ∃ e, Schedule I U e ∧ ∀ x y, f x y → Near e x y

private theorem grow {U : Set I} {f : I → I → Prop} (a : Built U f)
    (j i : I) (fresh : j ∉ U) (parent : i ∈ U ∨ i = j)
    (inside : ∀ x y, f x y → x ∈ U) :
    Built (insert j U) (fun x y => f x y ∨ x = j ∧ y = i ∨ x = i ∧ y = j) := by
  right
  rcases a with rfl|⟨e,s,h⟩
  · simp only [Set.notMem_empty, false_or] at parent
    subst i
    rw [show insert j (∅ : Set I) = {j} by ext; simp]
    refine ⟨_,Schedule.root j,?_⟩
    rintro x y (l|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact (inside x y l).elim
    · exact .inl rfl
    exact .inl rfl
  have ex : ∃ p ∈ U, i = j ∨ p = i := by
    rcases parent with m|rfl
    · exact ⟨_,m,.inr rfl⟩
    have q : U.Nonempty := by
      clear h inside fresh
      induction s with
      | root x => exact ⟨x,rfl⟩
      | attach => exact ⟨_,.inl rfl⟩
    exact ⟨_,q.choose_spec,.inl rfl⟩
  obtain ⟨p,m,z⟩ := ex
  refine ⟨_,Schedule.attach s m fresh,?_⟩
  intro x y k
  unfold Near at *
  grind

private def meet (bag : B → List I) (J : Set B) (x y : I) :=
  ∃ b ∈ J, x ∈ bag b ∧ y ∈ bag b

private theorem addBag (bag : B → List I) (J : Set B) (b : B)
    (a : Built (span bag J) (meet bag J)) (width : (bag b).length ≤ 2)
    (repeatPair : ∀ x ∈ bag b, ∀ y ∈ bag b, x ∈ span bag J → y ∈ span bag J →
      meet bag J x y) :
    Built (span bag (insert b J)) (meet bag (insert b J)) := by
  let U := span bag J
  let f := meet bag J
  have inner : ∀ x y, f x y → x ∈ U := by
    rintro x y ⟨c,m,h,_⟩; exact ⟨c,m,h⟩
  have eq : span bag (insert b J) = {x | x ∈ bag b ∨ x ∈ U} := by
    ext; simp [span,U]
  rw [eq]
  suffices ∃ e, (Schedule I {x | x ∈ bag b ∨ x ∈ U} e ∨ {x | x ∈ bag b ∨ x ∈ U} = ∅) ∧
      (∀ x y, f x y → Near e x y) ∧ (∀ x ∈ bag b, ∀ y ∈ bag b, Near e x y) by
    obtain ⟨e,s,h,k⟩ := this
    rcases s with s|s
    · right; refine ⟨e,s,?_⟩
      rintro x y ⟨c,rfl|m,u,v⟩
      · exact k x u y v
      exact h x y ⟨c,m,u,v⟩
    exact .inl s
  have old (sub : ∀ x ∈ bag b, x ∈ U) :
      {x | x ∈ bag b ∨ x ∈ U} = U := by ext; simp; grind
  by_cases sub : ∀ x ∈ bag b, x ∈ U
  · rw [old sub]
    rcases a with q|⟨e,s,h⟩
    · refine ⟨fun _ _ => True,.inr q,fun _ _ _ => .inr (.inl trivial),
        fun _ _ _ _ => .inr (.inl trivial)⟩
    exact ⟨e,.inl s,h,fun x m y n => h x y (repeatPair x m y n (sub x m) (sub y n))⟩
  push Not at sub
  obtain ⟨j,m,n⟩ := sub
  obtain ⟨i,k⟩ : ∃ i, ∀ x, x ∈ bag b ↔ x = j ∨ x = i := by
    generalize bag b = xs at width m ⊢
    rcases xs with _|⟨x,_|⟨y,_|⟨z,zs⟩⟩⟩ <;> simp_all only [List.length_cons,List.length_nil,
      List.mem_cons,List.not_mem_nil,or_false]
    · subst j; exact ⟨x,by simp⟩
    · rcases m with rfl|rfl
      · exact ⟨y,by simp⟩
      exact ⟨x,by simp [or_comm]⟩
    omega
  have pack : ∃ e, Schedule I {x | x ∈ bag b ∨ x ∈ U} e ∧
      (∀ x y, f x y → Near e x y) ∧ Near e j i := by
    by_cases p : i ∈ U ∨ i = j
    · have seteq : {x | x ∈ bag b ∨ x ∈ U} = insert j U := by ext; simp [k]; grind
      rw [seteq]
      rcases grow a j i n p inner with z|⟨e,s,h⟩
      · have v : j ∈ insert j (span bag J) := .inl rfl
        rw [z] at v; contradiction
      exact ⟨e,s,fun x y t => h x y (.inl t),h j i (.inr (.inl ⟨rfl,rfl⟩))⟩
    have seteq : {x | x ∈ bag b ∨ x ∈ U} = insert i (insert j U) := by ext; simp [k]; grind
    rw [seteq]
    have g := grow a j j n (.inr rfl) inner
    rcases grow g i j (by simp [U] at p ⊢; tauto) (.inl (.inl rfl)) (by
      intro x y z
      rcases z with z|z|z
      · exact .inr (inner _ _ z)
      · exact .inl z.1
      exact .inl z.1) with z|⟨e,s,h⟩
    · have v : i ∈ insert i (insert j (span bag J)) := .inl rfl
      rw [z] at v; contradiction
    exact ⟨e,s,fun x y t => h x y (.inl (.inl t)),h j i (.inr (.inr ⟨rfl,rfl⟩))⟩
  obtain ⟨e,s,h,u⟩ := pack
  refine ⟨e,.inl s,h,?_⟩
  simp only [k,Near] at u ⊢
  grind

private theorem extend {bag : B → List I} {J : Set B} {d : B → B → Prop}
    (h : Tables.Tree (fun b => {i | i ∈ bag b}) d J)
    (width : ∀ b, (bag b).length ≤ 2) : Built (span bag J) (meet bag J) := by
  induction h with
  | root b =>
    have eq : ({b} : Set B) = insert b ∅ := by ext; simp
    rw [eq]
    exact addBag bag ∅ b (.inl (by ext; simp [span])) (width b) (by simp [span])
  | @attach A p x _ old _ _ run ih =>
    apply addBag bag A x ih (width x)
    rintro i u j v ⟨b,m,a⟩ ⟨c,n,k⟩
    exact ⟨p,old,run b m i a u,run c n j k v⟩

/-- A nonempty width-one support extends to an exact supporting schedule.
The added links between components need no overlap. -/
theorem extendLayout [Nonempty I] [DecidableEq B] [AddMonoid C]
    {Q : ChargedRunner T L O C} {r : I → T} {A : Type} {p : Bags.Problem I A}
    {l : Bags.Layout I B} (v : Bags.Valid p l 1) (h : Q.Support r p.active) :
    ∃ e : I → I → Bool, Schedule I Set.univ (fun i j => e i j = true) ∧ Q.Support r e := by
  classical
  have a := extend v.running v.width
  have eq : span l.bag Set.univ = Set.univ := by
    exact Set.eq_univ_of_forall fun i => ⟨_,trivial,v.owns i⟩
  rw [eq] at a
  rcases a with a|⟨e,s,m⟩
  · exact (Set.univ_nonempty.ne_empty a).elim
  refine ⟨fun i j => decide (e i j),by simpa using s,?_⟩
  intro t c z
  apply h t c
  intro i j f u w
  obtain ⟨b,x,y⟩ := v.covers i j f
  rcases m i j ⟨b,trivial,x,y⟩ with rfl|k|k
  · rfl
  · exact z i j (decide_eq_true k) u w
  exact (z j i (decide_eq_true k) w u).symm

end Incidence.Ears
