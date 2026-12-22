module

public import CRT.Representations.Feedback.ChargedLift

/-!
# How many eligible concrete states must survive?

Use `exactSize` for the cost of one representative per base state.
When a root reaches the whole base, `rootMinimum` reduces the problem
to comparing concrete orbits. Ineligible successors cannot be pruned.
For example a hidden rotating phase may require a complete cycle even
when all phases have identical observations. Counts price retained
states of the fixed runner, independently of the charge on each step.
-/

@[expose] public section
noncomputable section

namespace Incidence.ChargedRunner

open Finset
open scoped Classical

variable {S T L O C : Type} {P : ChargedRunner S L O C} {Q : ChargedRunner T L O C}
  {f : S → T} {ok : S → Prop}

/-- A covering family of eligible representatives closed under the fixed
concrete transitions, including all successful edges. -/
def Retains (P : ChargedRunner S L O C) (f : S → T) (ok : S → Prop) (A : Finset S) :=
  (∀ x ∈ A, ok x) ∧ (∀ y, ∃ x ∈ A, f x = y) ∧
    ∀ x ∈ A, ∀ a c z, P.step x a = some (c,z) → z ∈ A

/-- Attainment is part of the minimum. No feasible set means no such n. -/
def Minimum (P : ChargedRunner S L O C) (f : S → T) (ok : S → Prop) (n : ℕ) :=
  (∃ A, P.Retains f ok A ∧ A.card = n) ∧ ∀ A, P.Retains f ok A → n ≤ A.card

/-- Feasibility alone suffices by well ordering. -/
theorem feasible : (∃ n, P.Minimum f ok n) ↔ ∃ A, P.Retains f ok A := by
  constructor
  · rintro ⟨_,⟨A,h,_⟩,_⟩
    exact ⟨A,h⟩
  · rintro ⟨A,h⟩
    have e : ∃ n, ∃ B, P.Retains f ok B ∧ B.card = n := ⟨_,A,h,rfl⟩
    exact ⟨_,Nat.find_spec e,fun B g => Nat.find_min' e ⟨B,g,rfl⟩⟩

section Size
variable [Fintype T] {A : Finset S}

private theorem full (g : P.Retains f ok A) : A.image f = univ := by
  ext y
  exact iff_of_true (mem_image.mpr (g.2.1 y)) (mem_univ _)

/-- At least one concrete state must remain for every required base state. -/
theorem Retains.lower (g : P.Retains f ok A) : Fintype.card T ≤ A.card := by
  have h : (A.image f).card ≤ A.card := card_image_le
  rwa [full g,card_univ] at h

/-- The base cardinal is attained exactly for a coherent section.
At equality each fibre in the retained family is a singleton. -/
theorem exactSize (h : P.Hom Q f) (ok : S → Prop) :
    P.Minimum f ok (Fintype.card T) ↔ ∃ s, P.Section Q f ok s := by
  constructor
  · rintro ⟨⟨A,g,e⟩,_⟩
    have inj : Set.InjOn f A := card_image_iff.mp (by rw [full g,card_univ,e])
    choose s hs r using g.2.1
    refine ⟨s,section_of_edges h r (fun y => g.1 _ (hs y)) ?_⟩
    intro y a c z u
    have t := h.2 (s y) a
    rw [r,u] at t
    cases v : P.step (s y) a with
    | none => simp [v] at t
    | some b =>
      simp [v] at t
      exact congrArg some (Prod.ext t.1.symm
        (inj (g.2.2 _ (hs y) a _ _ v) (hs z) (t.2.symm.trans (r z).symm)))
  · rintro ⟨s,g⟩
    refine ⟨⟨univ.image s,⟨?_,?_,?_⟩,?_⟩,fun _ k => k.lower⟩
    · intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact g.2.1 y
    · exact fun y => ⟨s y,mem_image_of_mem _ (mem_univ y),g.1 y⟩
    · intro x hx a c z e
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      rw [g.2.2.2] at e
      cases u : Q.step y a with
      | none => simp [u] at e
      | some b =>
        simp [u] at e
        exact mem_image.mpr ⟨_,mem_univ _,e.2⟩
    · rw [card_image_of_injective _ g.1.injective,card_univ]

end Size

variable [AddMonoid C]

/-- Every retained start brings its entire orbit with it. -/
theorem Retains.closed {A : Finset S} (g : P.Retains f ok A) {x : S} (hx : x ∈ A)
    {z : S} (hz : z ∈ P.orbit x) : z ∈ A := by
  obtain ⟨w,c,e⟩ := hz
  induction w generalizing x c with
  | nil =>
    simp [follow] at e
    exact e.2 ▸ hx
  | cons a w ih =>
    cases u : P.step x a with
    | none => simp [follow,u] at e
    | some b =>
      cases v : P.follow b.2 w with
      | none => simp [follow,u,v] at e
      | some d =>
        simp [follow,u,v] at e
        exact ih (g.2.2 x hx a _ _ u) d.1 (by rw [v,← e.2])

variable [Fintype S]

/-- Finite set of all successful endpoints from x. -/
def reached (P : ChargedRunner S L O C) (x : S) := univ.filter fun y => y ∈ P.orbit x

/-- Membership forgets the path and charge but keeps the full endpoint. -/
theorem mem_reached (x y : S) : y ∈ P.reached x ↔ y ∈ P.orbit x := by
  simp [reached]

/-- An eligible orbit over a reaching root is itself feasible. -/
theorem retainOrbit (h : P.Hom Q f) {x : S} (root : ∀ y, y ∈ Q.orbit (f x))
    (good : ∀ z ∈ P.orbit x, ok z) : P.Retains f ok (P.reached x) := by
  simp only [Retains,mem_reached]
  exact ⟨good,h.cover root,fun _ hy _ _ _ e => extend hy e⟩

/-- The optimal retained family can be taken to be a single eligible
root orbit. Quantifying over all root lifts avoids a spurious failure. -/
theorem rootMinimum (h : P.Hom Q f) (ok : S → Prop) (r : T)
    (root : ∀ y, y ∈ Q.orbit r) (n : ℕ) :
    P.Minimum f ok n ↔
      (∃ x, f x = r ∧ (∀ z ∈ P.orbit x, ok z) ∧ (P.reached x).card = n) ∧
      ∀ x, f x = r → (∀ z ∈ P.orbit x, ok z) → n ≤ (P.reached x).card := by
  have restrict (A : Finset S) (g : P.Retains f ok A) :
      ∃ x, f x = r ∧ (∀ z ∈ P.orbit x, ok z) ∧ (P.reached x).card ≤ A.card := by
    obtain ⟨x,hx,e⟩ := g.2.1 r
    exact ⟨x,e,fun z hz => g.1 z (g.closed hx hz),
      card_le_card fun z hz => g.closed hx ((mem_reached ..).mp hz)⟩
  have useOrbit (x : S) (e : f x = r) (g : ∀ z ∈ P.orbit x, ok z) :=
    retainOrbit h (by rw [e]; exact root) g
  constructor
  · rintro ⟨⟨A,g,rfl⟩,lo⟩
    obtain ⟨x,e,v,b⟩ := restrict A g
    exact ⟨⟨x,e,v,b.antisymm (lo _ (useOrbit x e v))⟩,fun y u w => lo _ (useOrbit y u w)⟩
  · rintro ⟨⟨x,e,g,rfl⟩,lo⟩
    refine ⟨⟨_,useOrbit x e g,rfl⟩,?_⟩
    intro A k
    obtain ⟨y,u,v,b⟩ := restrict A k
    exact (lo y u v).trans b

end Incidence.ChargedRunner
