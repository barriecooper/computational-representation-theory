module

public import CRT.Representations.Feedback.SiteCover
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Prod

/-!
# Owner partitions and incoming values

A site reads one predecessor. Self predecessors are external inputs.
Use `cover` to expose the remote read in the destination chart and
`accounting` to charge a refinement. Each read is priced separately
even when its value can also serve another destination. This protocol
does not optimise encodings or price the underlying site work.
-/

@[expose] public section

namespace Incidence.OwnerCost

variable {X I J W : Type} [Fintype X]

/-- A single binary relation with ordered read and write ports. -/
def sig : Signature where
  VSort := Unit
  Label := Unit
  finiteSort := inferInstance
  finiteLabel := inferInstance
  arity _ := 2
  sort _ _ := ()

/-- Position zero reads the predecessor, position one writes here. -/
def slot (d : X → X) (x : X) : ℕ → X
  | 0 => d x
  | _ + 1 => x

/-- One gate per destination. At sources both ports address the same site. -/
def network (d : X → X) : Presentation sig where
  Vertex _ := X
  Occurrence _ := X
  port _ i x := slot d x i.val
  finiteVertex _ := inferInstanceAs (Finite X)
  finiteOccurrence _ := inferInstanceAs (Finite X)

/-- Copy the word, retaining an unobservable Boolean choice per gate. -/
def words (W : Type) : Model sig where
  Vertex _ := W
  Occurrence _ := W × Bool
  port _ _ e := e.1

variable (d : X → X) (o : X → I)

/-- Each destination owns its equation and includes its predecessor.
Remote vertices are copies with no extra equations attached. -/
def cover : SiteCover (network d) I where
  V j _ x := o x = j ∨ ∃ y, o y = j ∧ d y = x
  E j _ x := o x = j
  closed j _ i x h := by
    change o x = j at h
    change o (slot d x i.val) = j ∨ ∃ y, o y = j ∧ d y = slot d x i.val
    generalize i.val = n
    cases n
    · exact Or.inr ⟨x,h,rfl⟩
    · exact Or.inl h

  vo _ x := ⟨o x,Or.inl rfl⟩
  eo _ x := ⟨o x,rfl⟩

/-- A partition refinement carries all read copies into the parent
because the equation and destination move together. -/
def refine (q : X → J) (p : J → I) (h : ∀ x, p (q x) = o x) :
    (cover d o).Refinement (cover d q) (Hom.id _) where
  parent := p
  vertices _ _ x hx := by
    rcases hx with a | ⟨y,b,c⟩
    · exact Or.inl ((h x).symm.trans (congrArg p a))
    · exact Or.inr ⟨y,(h y).symm.trans (congrArg p b),c⟩
  gates _ _ x a := (h x).symm.trans (congrArg p a)

/-- Every compatible assembly enforces the copy, even across disjoint owners. -/
theorem copy (a : Assignment (network d) (words W)) (x : X) :
    a.vertex () (d x) = a.vertex () x :=
  (a.port () (0 : Fin 2) x).trans (a.port () (1 : Fin 2) x).symm

/-- A vertex-only gluing with conflicting endpoints has no extension. -/
theorem crossing (v : X → W) (x : X) (bad : v (d x) ≠ v x) :
    ¬ ∃ a : Assignment (network d) (words W), a.vertex () = v := by
  rintro ⟨a,rfl⟩
  exact bad (copy d a x)

/-- Build a tagged witness from any predecessor-invariant labelling. -/
def realize (v : X → W) (h : ∀ x, v (d x) = v x) (tag : X → Bool) :
    Assignment (network d) (words W) where
  vertex _ := v
  occurrence _ x := (v x,tag x)
  port _ i x := by
    change v (slot d x i.val) = v x
    generalize i.val = n
    cases n
    · exact h x
    · rfl

/-- A destination's local read is precisely the assembled sender value.
When this is a cut the protocol sends that word to this chart. -/
theorem received (a : (cover d o).Matching (words W)) (x : X) :
    (a.val (o x)).vertex () ⟨d x, Or.inr ⟨x,rfl,rfl⟩⟩ =
      ((cover d o).join a).vertex () (d x) :=
  a.property.1 (o x) () (d x) _

open Finset
open scoped Classical

/-- Destinations taking one external input or one inter-owner word. -/
noncomputable def starts : Finset X :=
  univ.filter fun x => d x = x ∨ o (d x) ≠ o x

/-- A request has either a boundary address or different sender and receiver. -/
theorem mem_starts (x : X) : x ∈ starts d o ↔ d x = x ∨ o (d x) ≠ o x := by
  simp only [starts, mem_filter, mem_univ, true_and]

/-- One setup per provisioned owner plus one word per incoming request. -/
noncomputable def price [Fintype I] := Fintype.card I + (starts d o).card

/-- Coarsening owners can remove crossings but cannot create them. -/
theorem monotone (q : X → J) (p : J → I) (h : ∀ x, p (q x) = o x) :
    starts d o ⊆ starts d q := by
  intro x hx
  simp only [starts, mem_filter, mem_univ, true_and] at hx ⊢
  exact hx.imp_right fun ne eq => ne ((h _).symm.trans ((congrArg p eq).trans (h _)))

/-- Exact refinement charge without subtraction of owner counts.
The new requests are precisely previously internal reads split by the child. -/
theorem accounting [Fintype I] [Fintype J] (q : X → J) (p : J → I)
    (h : ∀ x, p (q x) = o x) :
    price d q + Fintype.card I =
      price d o + Fintype.card J + (starts d q \ starts d o).card := by
  have a := card_sdiff_add_card_eq_card (monotone d o q p h)
  unfold price
  omega

/-- A uniform bound on setups and new reads per old setup suffices
for a constant-factor simulation, with old inputs still charged once. -/
theorem bounded [Fintype I] [Fintype J] (q : X → J) (p : J → I)
    (h : ∀ x, p (q x) = o x) (k : ℕ)
    (budget : Fintype.card J + (starts d q \ starts d o).card ≤ k * Fintype.card I) :
    price d q ≤ (k + 1) * price d o := by
  have a := accounting d o q p h
  unfold price at *
  rw [Nat.add_mul, Nat.mul_add, one_mul]
  omega

/-- The open recurrence with free initial sites and one implementation
bit per tick is exactly the incidence assignment space. In particular
there is no hidden extra freedom in the word component of a gate. -/
def recurrence (W : Type) :
    Assignment (network d) (words W) ≃
      ({v : X → W // ∀ x, v (d x) = v x} × (X → Bool)) where
  toFun a := (⟨a.vertex (), copy d a⟩,fun x => (a.occurrence () x).2)
  invFun p := realize d p.1.val p.1.property p.2
  left_inv a := by
    apply Hom.ext_components
    · funext s
      cases s
      rfl
    · funext r x
      cases r
      exact Prod.ext (a.port () (1 : Fin 2) x) rfl
  right_inv _ := rfl

end Incidence.OwnerCost
