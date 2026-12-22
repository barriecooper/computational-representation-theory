module

public import CRT.Representations.Morphisms.SignedJoin

/-!
# Signed gluing along a running-intersection order

A bag records part of a global assignment. The attachment operation
extends a compatible assignment by one bag. The signed criterion also
requires partners for all choices, including those of zero weight.
-/

@[expose] public section
noncomputable section
namespace Incidence.Tables

variable {J V W k : Type} [Field k]

/-- The new bag meets the preceding union only through its parent.
Empty intersections can join separate components. -/
inductive Tree (bag : J → Set V) (edge : J → J → Prop) : Set J → Prop
  | root (j : J) : Tree bag edge {j}
  | attach {S : Set J} {i j : J} (prev : Tree bag edge S) (old : i ∈ S)
      (fresh : j ∉ S) (link : edge i j)
      (running : ∀ l ∈ S, ∀ v, v ∈ bag l → v ∈ bag j → v ∈ bag i) :
      Tree bag edge (insert j S)

/-- A choice records one allowed assignment, identifiable from its bag.
Values of read outside the bag play no role. -/
structure Cover (J V W : Type) where
  bag : J → Set V
  L : J → Type
  read : ∀ j, L j → V → W
  ident : ∀ j x y, (∀ v ∈ bag j, read j x v = read j y v) → x = y

namespace Cover
variable (D : Cover J V W) {S : Set J} {i j : J}

/-- Assignments on the intersection of two bags. -/
abbrev Key (i j : J) := ↥(D.bag i ∩ D.bag j) → W

/-- Read the shared coordinates from the first bag. -/
def first (i j : J) (x : D.L i) : D.Key i j := fun v => D.read i x v
/-- Read the same coordinates from the second bag. -/
def second (i j : J) (x : D.L j) : D.Key i j := fun v => D.read j x v

/-- Each local choice has a matching partner in the other bag, in both directions. -/
def Available (i j : J) :=
  (∀ x, ∃ y, D.first i j x = D.second i j y) ∧
  (∀ y, ∃ x, D.first i j x = D.second i j y)

/-- The two signed tables induce identical weights on the shared coordinates. -/
def Agree (m : ∀ j, D.L j →₀ k) (i j : J) :=
  send (D.first i j) (m i) = send (D.second i j) (m j)

/-- The assignment agrees with one allowed choice throughout the bag. -/
def OK (j : J) (x : V → W) := ∃ a, ∀ v ∈ D.bag j, x v = D.read j a v

/-- A global assignment satisfying every bag included so far. -/
abbrev Pack (S : Set J) := {x : V → W // ∀ j ∈ S, D.OK j x}

/-- Recover the allowed local choice of a packed assignment. -/
def get (h : i ∈ S) (x : D.Pack S) := (x.property i h).choose

/-- Reading the recovered choice agrees with the assignment on the bag. -/
theorem reads (h : i ∈ S) (x : D.Pack S) : ∀ v ∈ D.bag i, x.val v = D.read i (D.get h x) v :=
  (x.property i h).choose_spec

/-- The bag identifies the choice uniquely. -/
theorem get_eq (h : i ∈ S) (x : D.Pack S) (c : D.L i)
    (e : ∀ v ∈ D.bag i, x.val v = D.read i c v) : D.get h x = c :=
  D.ident i _ _ fun v hv => (D.reads h x v hv).symm.trans (e v hv)

/-- A global signed table has consistent overlap weights on every pair. -/
theorem necessary (u : D.Pack S →₀ k) (hi : i ∈ S) (hj : j ∈ S) :
    send (D.first i j) (send (D.get hi) u) = send (D.second i j) (send (D.get hj) u) := by
  rw [compose,compose]
  congr 2
  funext x v
  exact (D.reads hi x v v.property.1).symm.trans (D.reads hj x v v.property.2)

section Attach
variable (old : i ∈ S)
  (run : ∀ l ∈ S, ∀ v, v ∈ D.bag l → v ∈ D.bag j → v ∈ D.bag i)

/-- An existing assignment paired with a new choice agreeing on the parent overlap. -/
abbrev Link (old : i ∈ S) (j : J) :=
  Joint (D.first i j ∘ D.get old) (D.second i j)

open scoped Classical in
/-- Overwrite the new bag using the attached choice. -/
def splice (z : D.Link old j) : V → W :=
  fun v => if v ∈ D.bag j then D.read j z.val.2 v else z.val.1.val v

include run in
/-- Running intersection protects the values in all earlier bags. -/
theorem untouched (z : D.Link old j) (l : J) (hl : l ∈ S) (v : V) (hv : v ∈ D.bag l) :
    D.splice old z v = z.val.1.val v := by
  unfold splice
  split
  · rename_i h
    have t := run l hl v hv h
    exact (congrFun z.property ⟨v,t,h⟩).symm.trans (D.reads old z.val.1 v t).symm
  · rfl

open scoped Classical in
/-- The new bag has exactly the proposed values. -/
theorem updated (z : D.Link old j) (v : V) (h : v ∈ D.bag j) :
    D.splice old z v = D.read j z.val.2 v := by simp [splice,h]

/-- Extend a packed assignment by a compatible choice on the fresh bag. -/
def attach (z : D.Link old j) : D.Pack (insert j S) := by
  refine ⟨D.splice old z,?_⟩
  rintro l (rfl|hl)
  · exact ⟨_,D.updated old z⟩
  · exact ⟨_,fun v hv => (D.untouched old run z l hl v hv).trans (D.reads hl z.val.1 v hv)⟩

include run in
/-- Attachment preserves every previously selected local choice. -/
theorem prior (z : D.Link old j) (l : J) (hl : l ∈ S) :
    D.get (Set.mem_insert_of_mem j hl) (D.attach old run z) = D.get hl z.val.1 :=
  D.get_eq _ _ _ fun v hv =>
    (D.untouched old run z l hl v hv).trans (D.reads hl z.val.1 v hv)

include run in
/-- The recovered choice at the new bag is the one supplied. -/
theorem added (z : D.Link old j) :
    D.get (Set.mem_insert j S) (D.attach old run z) = z.val.2 :=
  D.get_eq _ _ _ (D.updated old z)

end Attach

/-- Each allowed choice occurs in some global assignment on this family. -/
def coverAll (S : Set J) := ∀ i (h : i ∈ S), Function.Surjective (D.get h)

/-- A global signed table projects to all specified local tables. -/
def Realized (S : Set J) (m : ∀ j, D.L j →₀ k) :=
  ∃ u : D.Pack S →₀ k, ∀ i (h : i ∈ S), send (D.get h) u = m i

/-- Surjectivity is proved together with the extension. This keeps
zero-weight choices available as partners in subsequent attachments. -/
theorem induction_step {edge : J → J → Prop} (tree : Tree D.bag edge S)
    (avail : ∀ i j, edge i j → D.Available i j)
    (m : ∀ j, D.L j →₀ k) (agree : ∀ i j, edge i j → D.Agree m i j) :
    D.coverAll S ∧ D.Realized S m := by
  induction tree with
  | root j =>
    let f : D.L j → D.Pack {j} := fun c => ⟨D.read j c,by
      intro i hi
      obtain rfl : i = j := hi
      exact ⟨c,fun _ _ => rfl⟩⟩
    have id (c : D.L j) : D.get (Set.mem_singleton j) (f c) = c :=
      D.get_eq _ _ _ fun _ _ => rfl
    constructor
    · intro i hi
      obtain rfl : i = j := hi
      exact fun c => ⟨f c,id c⟩
    · refine ⟨send f (m j),?_⟩
      intro i hi
      obtain rfl : i = j := hi
      rw [compose]
      exact identity _ id _
  | @attach S i j prev old fresh link run ih =>
    obtain ⟨sur,μ,hμ⟩ := ih
    obtain ⟨a,b⟩ := avail i j link
    have ab : ∀ x, ∃ y, (D.first i j ∘ D.get old) x = D.second i j y :=
      fun x => a _
    have ba : ∀ y, ∃ x, (D.first i j ∘ D.get old) x = D.second i j y := by
      intro y
      obtain ⟨c,h⟩ := b y
      obtain ⟨x,rfl⟩ := sur i old c
      exact ⟨x,h⟩
    constructor
    · rintro l (rfl|hl) c
      · obtain ⟨x,e⟩ := ba c
        let z : D.Link old l := ⟨(x,c),e⟩
        exact ⟨_,D.added old run z⟩
      · obtain ⟨x,rfl⟩ := sur l hl c
        obtain ⟨y,e⟩ := ab x
        let z : D.Link old j := ⟨(x,y),e⟩
        exact ⟨_,D.prior old run z l hl⟩
    · have e : send (D.first i j ∘ D.get old) μ = send (D.second i j) (m j) := by
        rw [← compose,hμ]
        exact agree i j link
      obtain ⟨z,u,v⟩ := couple _ _ ab ba μ (m j) e
      refine ⟨send (D.attach old run) z,?_⟩
      rintro l (rfl|hl)
      · rw [compose]
        exact (congrArg (fun f => send f z) (funext (D.added old run))).trans v
      · rw [compose]
        have eq : D.get (Set.mem_insert_of_mem j hl) ∘ D.attach old run =
            D.get hl ∘ left (D.first i j ∘ D.get old) (D.second i j) :=
          funext fun p => D.prior old run p l hl
        rw [eq,← compose,u,hμ]

/-- With mutual support on a join tree, agreement on links characterises signed realisability. -/
theorem criterion {edge : J → J → Prop} (tree : Tree D.bag edge Set.univ)
    (avail : ∀ i j, edge i j → D.Available i j) (m : ∀ j, D.L j →₀ k) :
    D.Realized Set.univ m ↔ ∀ i j, edge i j → D.Agree m i j := by
  constructor
  · rintro ⟨u,h⟩ i j _
    unfold Agree
    rw [← h i (Set.mem_univ i),← h j (Set.mem_univ j)]
    exact D.necessary u _ _
  · exact fun h => (D.induction_step tree avail m h).2
end Cover
end Incidence.Tables
