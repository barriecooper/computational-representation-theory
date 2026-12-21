module

public import CRT.Representations.Feedback.TimeExpansion

/-!
# Complete witness descent on incidence sites

Use a chart for any subdiagram closed under ports. Include boundary copies
when an equation needs a remote value. Owners certify coverage but impose
no disjointness. The matching test compares tags even if all observable
values agree. Start with `SiteCover.descent`, then use `pull` for a change
of charts or time horizon. All constructions use the original port indices.
-/

@[expose] public section

namespace Incidence

universe u v w

variable {S : Signature.{u}} {A B : Presentation.{u,v} S} {I J : Type*}
  {M : Model.{u,w} S}

/-- Arbitrary chart membership. Each occurrence brings all its ports.
An owner selects one available copy of every site, including nullary gates. -/
structure SiteCover (A : Presentation S) (I : Type*) where
  V : I → (s : S.VSort) → A.Vertex s → Prop
  E : I → (r : S.Label) → A.Occurrence r → Prop
  closed : ∀ j r i e, E j r e → V j _ (A.port r i e)
  vo : ∀ s x, {j // V j s x}
  eo : ∀ r e, {j // E j r e}

namespace SiteCover

variable (C : SiteCover A I)

/-- A subpresentation with one typed copy per included site in this chart. -/
def chart (j : I) : Presentation S where
  Vertex s := {x // C.V j s x}
  Occurrence r := {e // C.E j r e}
  port r i e := ⟨A.port r i e.val, C.closed j r i _ e.property⟩
  finiteVertex s := by let := A.finiteVertex s; infer_instance
  finiteOccurrence r := by let := A.finiteOccurrence r; infer_instance

/-- Forget chart membership without changing port positions. -/
def incl (j : I) : Hom (C.chart j).toDiagram A.toDiagram :=
  ⟨fun _ x => x.val, fun _ e => e.val, fun _ _ _ => rfl⟩

/-- Local assignments agree with the designated copy on both sorts of data.
This compares each pair via its owner even for repeated constraints. -/
def Matching (M : Model S) :=
  {p : ∀ j, Assignment (C.chart j) M //
    (∀ j s x h, (p j).vertex s ⟨x,h⟩ =
      (p (C.vo s x).val).vertex s ⟨x,(C.vo s x).property⟩) ∧
    (∀ j r e h, (p j).occurrence r ⟨e,h⟩ =
      (p (C.eo r e).val).occurrence r ⟨e,(C.eo r e).property⟩)}

/-- Read every copy from one complete witness. -/
def split (p : Assignment A M) : C.Matching M :=
  ⟨fun j => p.restrict (C.incl j), fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- Assemble each field from its owner. The gate owner's local equation
and vertex agreement give the global equation at each indexed port. -/
def join (p : C.Matching M) : Assignment A M where
  vertex s x := (p.val (C.vo s x).val).vertex s ⟨x,(C.vo s x).property⟩
  occurrence r e := (p.val (C.eo r e).val).occurrence r ⟨e,(C.eo r e).property⟩
  port r i e := by
    rw [← p.property.1 (C.eo r e).val _ _ (C.closed _ r i e (C.eo r e).property)]
    exact (p.val (C.eo r e).val).port r i ⟨e,(C.eo r e).property⟩

/-- Complete assignments are equivalent to matching chart assignments.
No uniqueness of a gate witness given its ports is needed. -/
def descent (M : Model S) : Assignment A M ≃ C.Matching M where
  toFun := C.split
  invFun := C.join
  left_inv _ := by apply Hom.ext_components <;> rfl
  right_inv p := by
    apply Subtype.ext
    funext j
    apply Hom.ext_components
    · funext s x
      exact (p.property.1 j s x.val x.property).symm
    · funext r e
      exact (p.property.2 j r e.val e.property).symm

variable (D : SiteCover B J)

/-- A child chart maps into one parent, including all ghost ports.
Take the identity diagram map for refinement on the same carrier. -/
structure Refinement (f : Hom B.toDiagram A.toDiagram) where
  parent : J → I
  vertices : ∀ j s x, D.V j s x → C.V (parent j) s (f.vertex s x)
  gates : ∀ j r e, D.E j r e → C.E (parent j) r (f.occurrence r e)

/-- The port square uses exactly the underlying diagram map. -/
def liftChart {f : Hom B.toDiagram A.toDiagram} (R : C.Refinement D f) (j : J) :
    Hom (D.chart j).toDiagram (C.chart (R.parent j)).toDiagram where
  vertex s x := ⟨_, R.vertices j s _ x.property⟩
  occurrence r e := ⟨_, R.gates j r _ e.property⟩
  port r i e := Subtype.ext (f.port r i e.val)

/-- Restrict directly from parent assignments, even if owners change. -/
def pull {f : Hom B.toDiagram A.toDiagram} (R : C.Refinement D f)
    (p : C.Matching M) : D.Matching M := by
  refine ⟨fun j => (p.val (R.parent j)).restrict (C.liftChart D R j), ?_, ?_⟩
  · intro j s x h
    exact (p.property.1 _ _ _ (R.vertices j s x h)).trans
      (p.property.1 _ _ _ (R.vertices _ s x (D.vo s x).property)).symm
  · intro j r e h
    exact (p.property.2 _ _ _ (R.gates j r e h)).trans
      (p.property.2 _ _ _ (R.gates _ r e (D.eo r e).property)).symm

/-- Assembly commutes with refinement, including copies crossing a boundary. -/
theorem naturality {f : Hom B.toDiagram A.toDiagram} (R : C.Refinement D f)
    (p : C.Matching M) : D.join (C.pull D R p) = (C.join p).restrict f := by
  apply Hom.ext_components
  · funext s x
    exact p.property.1 _ _ _ (R.vertices _ s x (D.vo s x).property)
  · funext r e
    exact p.property.2 _ _ _ (R.gates _ r e (D.eo r e).property)

/-- A prefix-compatible chart map preserves the entire earlier frame,
including hidden occurrence data and the state ports of that frame. -/
theorem prefix_frame (T : TimeExpansion.Slice.{u,v} S) {m n : ℕ} (h : m ≤ n)
    (P : SiteCover (T.expand n) I) (Q : SiteCover (T.expand m) J)
    (R : P.Refinement Q (T.prefix h)) (p : P.Matching M) (k : Fin m) :
    (T.toSchedule (Q.join (P.pull Q R p))).frame k =
      (T.toSchedule (P.join p)).frame (Fin.castLE h k) := by
  rw [P.naturality Q R, T.prefix_frame]

end SiteCover
end Incidence
