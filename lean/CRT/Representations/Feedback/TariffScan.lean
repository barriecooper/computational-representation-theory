module

public import CRT.Representations.Feedback.TreeSolve

/-!
# Price-independent message boundaries

Use stable on any subtree. The exposed left root must survive routing
at each join. Other overlaps are harmless for this invariant, though
optimisation requires the stronger distinctness certificate.
-/

@[expose] public section
namespace Incidence.Join
variable {I A : Type} [DecidableEq I]

/-- A merge never redirects its visible left root into the child. -/
def Visible : Shape I → Prop
  | .tip _ => True
  | .join l r => Visible l ∧ Visible r ∧ root l ∉ nodes r

/-- Every legal solver traversal protects all its visible roots. -/
theorem visible {s : Shape I} (h : distinct s) : Visible s := by
  induction s with
  | tip => trivial
  | join l r a b => exact ⟨a h.1,b h.2.1,Finset.disjoint_left.mp h.2.2 (inside l)⟩

/-- Surviving boundary entries in actual order, including multiplicities. -/
def front (d : Input I A) (s : Shape I) :=
  (run d s).1.map fun x => x.pick (root s)

private theorem step (d : Input I A) (l r : Shape I) (h : root l ∉ nodes r) :
    front d (.join l r) = (front d l).filterMap fun x =>
      if ((front d r).filter (d.test (root l) (root r) x)).isEmpty then none else some x := by
  simp only [front,run,root,List.map_filterMap,List.filterMap_map]
  apply List.filterMap_congr
  intro x _
  simp only [List.filter_map,Function.comp_def,List.isEmpty_map]
  change ((best (choices d l r (run d r).1 x)).map _).map _ =
    if (choices d l r (run d r).1 x).isEmpty then none else some _
  generalize choices d l r (run d r).1 x = ys
  have k := scan ys
  cases e : best ys with
  | none =>
    rw [e] at k
    change ys = [] at k
    simp [k]
  | some y =>
    have m := (winner e).1
    cases ys <;> simp_all [merge]

/-- Only rows at tips and tests on scanned links must coincide. No
price condition, comparison of winners or unique minimum is required. -/
theorem stable (d f : Input I A) (s : Shape I) (v : Visible s)
    (rows : ∀ i ∈ nodes s, d.rows i = f.rows i)
    (tests : ∀ i j, edge s i j → d.test i j = f.test i j) :
    front d s = front f s ∧ (run d s).2 = (run f s).2 := by
  induction s with
  | tip i => simp [front,run,rows i (inside (.tip i))]
  | join l r a b =>
    obtain ⟨hl,cl⟩ := a v.1 (fun i m => rows i (Finset.mem_union_left _ m))
      (fun i j e => tests i j (.inl e))
    obtain ⟨hr,cr⟩ := b v.2.1 (fun i m => rows i (Finset.mem_union_right _ m))
      (fun i j e => tests i j (.inr (.inl e)))
    constructor
    · rw [step d l r v.2.2,step f l r v.2.2,hl,hr,
        tests _ _ (.inr (.inr ⟨rfl,rfl⟩))]
    have len (t : Shape I) (h : front d t = front f t) :
        (run d t).1.length = (run f t).1.length := by
      simpa [front] using congrArg List.length h
    simp only [run,cl,cr,len l hl,len r hr]

end Incidence.Join
