module

public import CRT.Representations.Feedback.ForestExtension

/-!
# The width-one boundary for the actual bag interface

On nonempty label types, recognition succeeds exactly when some
uniformly sufficient interaction graph admits a valid width-one layout.
The automatic solver itself can skip layout construction.
-/

@[expose] public section
namespace Incidence.Ears
open Join ChargedRunner
variable {I T L O C : Type} [DecidableEq I]

omit [DecidableEq I] in
private theorem change {J : Set I} {e f : I → I → Prop} {a b : I → Set I}
    (h : Tables.Tree a e J) (same : ∀ i ∈ J, a i = b i)
    (sub : ∀ x y, e x y → f x y) : Tables.Tree b f J := by
  induction h with
  | root => exact .root _
  | attach _ m n l k ih =>
    refine .attach (ih (fun i u => same i (.inr u))) m n (sub _ _ l) ?_
    intro x u t
    rw [← same x (.inr u),← same _ (.inl rfl),← same _ (.inr m)]
    exact k x u t

private theorem layout {J : Set I} {e : I → I → Prop} (s : Schedule I J e) :
    ∃ b : I → List I, Tables.Tree (fun i => {x | x ∈ b i}) e J ∧
      (∀ i ∈ J, i ∈ b i ∧ (b i).Nodup ∧ (b i).length ≤ 2 ∧ ∀ x ∈ b i, x ∈ J) ∧
      ∀ x y, e x y → x ∈ b y := by
  induction s with
  | root i =>
    refine ⟨fun x => [x],.root _,?_,by simp⟩
    simp
  | @attach A f i j prev m n ih =>
    obtain ⟨b,t,p,c⟩ := ih
    let a := fun x => if x = j then [i,j] else b x
    have eq (x) (u : x ∈ A) : a x = b x := by
      simp [a,show x ≠ j by rintro rfl; contradiction]
    have ne : i ≠ j := by rintro rfl; contradiction
    refine ⟨a,.attach (change t ?_ (fun _ _ h => .inl h)) m n (.inr ⟨rfl,rfl⟩) ?_,?_,?_⟩
    · intro x u; rw [eq x u]
    · intro x u y
      change y ∈ a x → y ∈ a j → y ∈ a i
      rw [eq x u,eq i m,show a j = [i,j] by simp [a]]
      intro h k
      rcases List.mem_cons.mp k with rfl|k
      · exact (p _ m).1
      have := (p x u).2.2.2 _ h
      rw [List.mem_singleton.mp k] at this
      contradiction
    · intro x h
      rcases h with rfl|u
      · simp [a,ne,m]
      rw [eq _ u]
      obtain ⟨z,w,d,k⟩ := p _ u
      exact ⟨z,w,d,fun y l => .inr (k y l)⟩
    · rintro x y (l|⟨rfl,rfl⟩)
      · rw [eq _ (prev.internal _ _ l).2]; exact c _ _ l
      simp [a]

/-- One bag per label on the same shape. A child pays for itself and
shares its parent. The root has a singleton bag. -/
theorem layoutOf {s : Shape I} {R : I → Set T} (k : Certified R Set.univ s)
    {A : Type} (p : Bags.Problem I A) (e : p.active = linksOf s) :
    ∃ l : Bags.Layout I I, Bags.Valid p l 1 := by
  obtain ⟨b,t,h,c⟩ := layout k.exactLinks
  refine ⟨⟨s,b,id⟩,k.unique,fun i => (k.covers i).mpr trivial,fun i => (h i trivial).1,
    fun i => (h i trivial).2.1,?_,t,fun i => (h i trivial).2.2.1⟩
  intro i j f
  rw [e] at f
  have a : edge s i j := by rw [← linksOf_eq]; exact f
  exact ⟨j,c i j a,(h j trivial).1⟩

/-- A width-one layout on any bag type suffices for recognition.
The reverse construction needs only the original label type. -/
theorem widthOne [Nonempty I] [AddMonoid C] [Fintype T] [DecidableEq T] [Fintype L]
    (Q : ChargedRunner T L O C) (r : I → T) (ids : List I) (ts : List T)
    (nd : ids.Nodup) (all : ∀ i, i ∈ ids) (full : ∀ t, t ∈ ts) :
    Q.traversal r ids ts ≠ none ↔
      ∃ (B : Type) (d : DecidableEq B) (p : Bags.Problem I Unit) (l : Bags.Layout I B),
        Q.Support r p.active ∧ @Bags.Valid I Unit B p l d 1 := by
  constructor
  · intro h
    cases a : Q.traversal r ids ts with
    | none => contradiction
    | some s =>
      have k := Q.discovered r ids ts nd all full a
      let p : Bags.Problem I Unit := ⟨fun _ => [()],linksOf s,fun _ _ _ _ => true,fun _ _ => 0⟩
      obtain ⟨l,v⟩ := layoutOf k p rfl
      refine ⟨I,inferInstance,p,l,treeSupport ?_,v⟩
      change Tables.Tree _ (fun i j => linksOf s i j = true) _
      rw [linksOf_eq]; exact k.running
  rintro ⟨B,d,p,l,h,v⟩ z
  exact (Q.recognises r ids ts nd all full).mp z (extendLayout v h)

end Incidence.Ears
