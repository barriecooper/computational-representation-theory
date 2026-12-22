module

public import CRT.Representations.Feedback.ChargedImage

/-!
# Coherent lifting of charged paths

Use `criterion` to decide whether one specified lift of a root extends
to a section. The orbit must stay eligible and the projection must be
injective there. Thus two words ending at one base state must agree
upstairs even when their bills differ. For a finite graph use `certificate`
with one reaching word per state and check every legal edge.
-/

@[expose] public section

namespace Incidence.ChargedRunner

variable {S T L O C : Type} {P : ChargedRunner S L O C} {Q : ChargedRunner T L O C}
  {f : S → T} {ok : S → Prop}

/-- A single eligible representative per state, exact on observations,
rejection, charges and successors. -/
def Section (P : ChargedRunner S L O C) (Q : ChargedRunner T L O C)
    (f : S → T) (ok : S → Prop) (s : T → S) : Prop :=
  Function.RightInverse s f ∧ (∀ y, ok (s y)) ∧ Q.Hom P s

/-- For a right inverse of an exact projection only successful edges
need testing. Observations and rejection follow automatically. -/
theorem section_of_edges (h : P.Hom Q f) {s : T → S}
    (r : Function.RightInverse s f) (eligible : ∀ y, ok (s y))
    (edges : ∀ y a c z, Q.step y a = some (c,z) → P.step (s y) a = some (c,s z)) :
    P.Section Q f ok s := by
  refine ⟨r,eligible,fun y => by rw [← h.1,r y],?_⟩
  intro y a
  cases e : Q.step y a with
  | none =>
    have g := h.2 (s y) a
    rw [r y,e] at g
    cases u : P.step (s y) a <;> simp [u] at g ⊢
  | some v => exact edges y a v.1 v.2 e

variable [AddMonoid C]

/-- Execute in word order and retain the final state, including on empty input. -/
def follow (P : ChargedRunner S L O C) (x : S) : List L → Option (C × S)
  | [] => some (0,x)
  | a :: w => (P.step x a).bind fun z =>
      (follow P z.2 w).map fun b => (z.1 + b.1,b.2)

/-- Forgetting the endpoint except for its observation gives the external test. -/
theorem observe (x : S) (w : List L) :
    P.view x w = (P.follow x w).map (fun b => (b.1,P.see b.2)) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    cases e : P.step x a <;> simp [view,follow,e,ih,Option.map_map,Function.comp_def]

/-- Concatenation adds charges in temporal order and passes the exact state. -/
theorem append (x : S) (u v : List L) :
    P.follow x (u ++ v) = (P.follow x u).bind fun z =>
      (P.follow z.2 v).map fun b => (z.1 + b.1,b.2) := by
  induction u generalizing x with
  | nil => simp [follow]
  | cons a u ih =>
    cases e : P.step x a with
    | none => simp [follow,e]
    | some z =>
      simp only [List.cons_append,follow,e,Option.bind_some,ih]
      cases P.follow z.2 u <;> simp [Option.map_map,Function.comp_def,add_assoc]

/-- Exact maps project the entire run, including failure. -/
theorem Hom.follow (h : P.Hom Q f) (x : S) (w : List L) :
    Q.follow (f x) w = (P.follow x w).map (fun z => (z.1,f z.2)) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    cases e : P.step x a <;>
      simp [ChargedRunner.follow,h.2,e,ih,Option.map_map,Function.comp_def]

/-- Every legal base word lifts at any specified representative, with
the very same total. Eligibility is a separate requirement. -/
theorem Hom.lift (h : P.Hom Q f) {x : S} {w : List L} {c : C} {y : T}
    (e : Q.follow (f x) w = some (c,y)) :
    ∃ z, P.follow x w = some (c,z) ∧ f z = y := by
  rw [h.follow] at e
  cases g : P.follow x w with
  | none => simp [g] at e
  | some t =>
    simp [g] at e
    exact ⟨t.2,by rw [← e.1],e.2⟩

/-- All successful endpoints, forgetting accumulated charges. -/
def orbit (P : ChargedRunner S L O C) (x : S) : Set S :=
  {z | ∃ w c, P.follow x w = some (c,z)}

/-- The empty path pins the starting representative. -/
theorem self (x : S) : x ∈ P.orbit x := ⟨[],0,rfl⟩

/-- Extend a legal path by one successful letter. -/
theorem extend {x y z : S} (r : y ∈ P.orbit x) {a : L} {c : C}
    (e : P.step y a = some (c,z)) : z ∈ P.orbit x := by
  obtain ⟨w,b,g⟩ := r
  exact ⟨w ++ [a],b+c,by rw [append,g]; simp [follow,e]⟩

/-- A rooted quotient is covered by the orbit of each root representative. -/
theorem Hom.cover (h : P.Hom Q f) {x : S} (root : ∀ y, y ∈ Q.orbit (f x)) :
    ∀ y, ∃ z ∈ P.orbit x, f z = y := by
  intro y
  obtain ⟨w,c,e⟩ := root y
  obtain ⟨z,g,r⟩ := h.lift e
  exact ⟨z,⟨w,c,g⟩,r⟩

/-- A coherent choice is forced at every endpoint reachable from its root. -/
theorem Section.forced {s : T → S} (g : P.Section Q f ok s)
    {x z : S} (pin : s (f x) = x) (hz : z ∈ P.orbit x) : s (f z) = z := by
  obtain ⟨w,c,hz⟩ := hz
  have e := g.2.2.follow (f x) w
  rw [pin,hz] at e
  cases t : Q.follow (f x) w with
  | none => simp [t] at e
  | some v =>
    simp [t] at e
    rw [e.2,g.1]

/-- Joint path consistency. One lift must work before all words are
quantified. Equal projected endpoints force equality regardless of cost. -/
theorem criterion (h : P.Hom Q f) (ok : S → Prop) (x : S)
    (root : ∀ y, y ∈ Q.orbit (f x)) :
    (∃ s, P.Section Q f ok s ∧ s (f x) = x) ↔
      (∀ z ∈ P.orbit x, ok z) ∧ Set.InjOn f (P.orbit x) := by
  constructor
  · rintro ⟨s,g,pin⟩
    refine ⟨fun z hz => g.forced pin hz ▸ g.2.1 (f z),?_⟩
    intro u hu v hv e
    exact (g.forced pin hu).symm.trans ((congrArg s e).trans (g.forced pin hv))
  rintro ⟨legal,inj⟩
  choose s hs r using h.cover root
  refine ⟨s,section_of_edges h r (fun y => legal _ (hs y)) ?_,inj (hs _) (self _) (r _)⟩
  intro y a c z e
  have t := h.2 (s y) a
  rw [r,e] at t
  cases g : P.step (s y) a with
  | none => simp [g] at t
  | some v =>
    simp [g] at t
    have eq := inj (extend (hs y) g) (hs z) (t.2.symm.trans (r z).symm)
    exact congrArg some (Prod.ext t.1.symm eq)

/-- Finite edge certificate for a fixed candidate root. Any system of
reaching words works, including a nonempty loop chosen for the root. -/
theorem certificate (h : P.Hom Q f) (ok : S → Prop) (x : S)
    (w : T → List L) (bill : T → C)
    (routes : ∀ y, Q.follow (f x) (w y) = some (bill y,y)) :
    ((∀ z ∈ P.orbit x, ok z) ∧ Set.InjOn f (P.orbit x)) ↔
      ∃ s : T → S, s (f x) = x ∧ (∀ y, P.follow x (w y) = some (bill y,s y)) ∧
        (∀ y, ok (s y)) ∧
        ∀ y a c z, Q.step y a = some (c,z) → P.step (s y) a = some (c,s z) := by
  rw [← criterion h ok x (fun y => ⟨_,_,routes y⟩)]
  constructor
  · rintro ⟨s,g,pin⟩
    refine ⟨s,pin,?_,g.2.1,?_⟩
    · intro y
      rw [← pin,g.2.2.follow,routes]
      rfl
    · intro y a c z e
      rw [g.2.2.2,e]
      rfl
  · rintro ⟨s,pin,hs,legal,edges⟩
    refine ⟨s,section_of_edges h ?_ legal edges,pin⟩
    intro y
    have e := h.follow x (w y)
    rw [routes,hs] at e
    exact (Prod.mk.inj (Option.some.inj e)).2.symm

/-- Reaching paths force uniqueness for a pinned root even if other
root lifts could support different sections. -/
theorem pinned {x : S} (root : ∀ y, y ∈ Q.orbit (f x)) {s t : T → S}
    (g : P.Section Q f ok s) (k : P.Section Q f ok t)
    (a : s (f x) = x) (b : t (f x) = x) : s = t := by
  funext y
  obtain ⟨w,c,e⟩ := root y
  have eq := g.2.2.follow (f x) w
  rw [a,e,← b,k.2.2.follow,e] at eq
  exact (Prod.mk.inj (Option.some.inj eq)).2.symm

/-- Apply joint path consistency to the actual canonical residuals.
Cancellation is used to obtain the projection, nowhere in transport. -/
theorem coreCriterion (hc : P.Cancels) (ok : S → Prop) (x : S)
    (root : ∀ y, y ∈ P.core.orbit (P.code x)) :
    (∃ s, P.Section P.core P.code ok s ∧ s (P.code x) = x) ↔
      (∀ z ∈ P.orbit x, ok z) ∧ Set.InjOn P.code (P.orbit x) :=
  criterion (P.core_hom hc) ok x root

end Incidence.ChargedRunner
