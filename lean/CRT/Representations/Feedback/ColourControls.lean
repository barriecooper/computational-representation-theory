module

public import CRT.Representations.Feedback.RootTree
public import CRT.Representations.Feedback.ColourRunner

/-!
# Pairwise choices at a shared terminal

The same three base bags form a join tree for both examples. Each
individual orbit costs two. The triangle has sections on every pair
but needs five states globally. Replacing one incidence gives a common
colour and reduces the minimum to four.
-/

@[expose] public section
noncomputable section
namespace Incidence.ColourRunner
open ChargedRunner Finset

/-- The three sides of a triangle, regarded as allowed colours. -/
def triangle : Fin 3 → Finset (Fin 3) :=
  fun i => if i = 0 then {0,1} else if i = 1 then {1,2} else {0,2}

/-- Change the last row's second colour from two to one. -/
def matched : Fin 3 → Finset (Fin 3) :=
  fun i => if i = 1 then {1,2} else {0,1}

/-- The first bag is the parent of both other bags. -/
def star (i j : Fin 3) := i = 0 ∧ j ≠ 0

private theorem region (i : Fin 3) (z : Option (Fin 3)) :
    z ∈ (base (Fin 3)).orbit (some i) ↔ z = some i ∨ z = none := by
  constructor
  · rintro ⟨_|⟨u,_|⟨v,w⟩⟩,c,e⟩
    · exact Or.inl (by simpa [follow] using (congrArg (Option.map Prod.snd) e).symm)
    · exact Or.inr (by simpa [follow,base] using (congrArg (Option.map Prod.snd) e).symm)
    · simp [follow,base] at e
  · rintro (rfl|rfl)
    · exact self _
    · exact ⟨[()],1,rfl⟩

/-- The common terminal lies in every bag and every visible root
occurs only in its own bag. This gives running intersection. -/
theorem starTree :
    Tables.Tree (fun i => (base (Fin 3)).orbit (some i)) star Set.univ := by
  have eq : (Set.univ : Set (Fin 3)) = insert 2 (insert 1 {0}) := by
    exact Set.ext (by decide : ∀ i : Fin 3, i ∈ Set.univ ↔ i ∈ insert 2 (insert 1 ({0} : Set (Fin 3))))
  rw [eq]
  refine Tables.Tree.attach (i := 0) ?_ (by simp) (by decide) (by unfold star; decide) ?_
  · refine Tables.Tree.attach (i := 0) (Tables.Tree.root 0) (by simp) (by decide) (by unfold star; decide) ?_
    intro l hl
    obtain rfl : l = 0 := hl
    exact fun _ a _ => a
  · intro l hl z a b
    simp only [region] at a b ⊢
    rcases a with rfl|rfl
    · simp at b
      subst l
      simp at hl
    · exact Or.inr rfl

/-- An individual lift always retains exactly its root and its terminal. -/
theorem two (i : Fin 3) (a : ↥(triangle i)) :
    ((concrete triangle).reached (.inl ⟨i,a⟩)).card = 2 := by
  classical
  have e : (concrete triangle).reached (.inl ⟨i,a⟩) =
      {Sum.inl ⟨i,a⟩,Sum.inr a.val} := by
    ext z
    simp [mem_reached,endpoints]
  rw [e]
  simp

/-- Every pair of rows, including repetitions, admits one exact section
of its two-root instance. -/
theorem pairs (i j : Fin 3) :
    let S := fun b : Bool => triangle (if b then i else j)
    ∃ s, (concrete S).Section (base Bool) (project S) (fun _ => True) s := by
  intro S
  apply (common S).mpr
  have p : ∀ i j, ∃ a, a ∈ triangle i ∧ a ∈ triangle j := by decide
  obtain ⟨a,b,c⟩ := p i j
  exact ⟨a,by rintro (_|_); exact c; exact b⟩

/-- Even the star edges cannot use their witnesses simultaneously. -/
theorem obstruction :
    ¬ ∃ s, (concrete triangle).Section (base (Fin 3)) (project triangle) (fun _ => True) s := by
  rw [common]
  decide

/-- Three roots plus two different terminal representatives are necessary
and sufficient, despite six states in the separate orbit counts. -/
theorem five : (concrete triangle).Minimum (project triangle) (fun _ => True) 5 := by
  have rows : ∀ i, (triangle i).Nonempty := by decide
  have lo : 4 < Fintype.card (Fin 3) + transversal triangle rows := by
    have m := optimum triangle rows
    obtain ⟨U,g,e⟩ := m.1
    have d := g.lower
    have b : Fintype.card (Option (Fin 3)) = 4 := by decide
    have ne : Fintype.card (Fin 3) + transversal triangle rows ≠ 4 := by
      intro q
      rw [q,← b] at m
      exact obstruction ((exactSize (exactMap triangle) _).mp m)
    omega
  have hi : transversal triangle rows ≤ 2 :=
    (hits_iff triangle rows 2).mp ⟨{0,1},by unfold Hits; decide,by decide⟩
  have e : Fintype.card (Fin 3) + transversal triangle rows = 5 := by
    rw [Fintype.card_fin] at lo ⊢
    omega
  exact e ▸ optimum triangle rows

/-- With the same prices, root count and row sizes, the common colour
one gives both an exact section and the sharp four-state implementation. -/
theorem four :
    (∃ s, (concrete matched).Section (base (Fin 3)) (project matched) (fun _ => True) s) ∧
    (concrete matched).Minimum (project matched) (fun _ => True) 4 := by
  have e := (common matched).mpr ⟨1,by decide⟩
  exact ⟨e,by simpa using (exactSize (exactMap matched) _).mpr e⟩

/-- Use the same concrete carrier for every pair of bags, including
the diagonal. Each pair has locally coherent compatible pins. -/
theorem separate (i j : Fin 3) :
    let P := concrete triangle
    let f := project triangle
    ∃ x y, P.LocalPin f (fun _ => True) (some i) x ∧
      P.LocalPin f (fun _ => True) (some j) y ∧ P.CompatibleStarts f x y := by
  have p : ∀ i j, ∃ a, a ∈ triangle i ∧ a ∈ triangle j := by decide
  obtain ⟨a,b,c⟩ := p i j
  let u : ↥(triangle i) := ⟨a,b⟩
  let v : ↥(triangle j) := ⟨a,c⟩
  exact ⟨.inl ⟨i,u⟩,.inl ⟨j,v⟩,
    ⟨rfl,fun _ _ => trivial,(agree triangle i i u u).mpr rfl⟩,
    ⟨rfl,fun _ _ => trivial,(agree triangle j j v v).mpr rfl⟩,
    (agree triangle i j u v).mpr rfl⟩

/-- There is no simultaneous system even if comparisons are restricted
to the two star edges. Pairwise witnesses cannot be spliced independently. -/
theorem noSimultaneous :
    let P := concrete triangle
    let f := project triangle
    ¬ ∃ x : Fin 3 → State triangle, (∀ i, P.LocalPin f (fun _ => True) (some i) (x i)) ∧
      ∀ i j, star i j → P.CompatibleStarts f (x i) (x j) := by
  rintro P f ⟨x,v,e⟩
  obtain ⟨s,h,_⟩ := (treePins (exactMap triangle) (cover _) starTree x v).mpr e
  exact obstruction ⟨s,h⟩

end Incidence.ColourRunner
