module

public import Mathlib.Logic.Relation
public import Mathlib.Logic.Embedding.Basic

@[expose] public section

namespace Incidence.InterfacePaths

open Relation

variable {V : Type*}

/-- Positive-length directed closed walks. A closed walk contains a cycle, so
this formulation tests acyclicity without having to choose a simple cycle. -/
def Acyclic (edge : V → V → Prop) : Prop := ∀ v, ¬ TransGen edge v v

/-- An instantaneous edge increases rank, and a delayed edge increases time. -/
theorem acyclic_of_time_rank (edge : V → V → Prop) (time rank : V → Nat)
    (forward : ∀ {a b}, edge a b →
      time a < time b ∨ time a = time b ∧ rank a < rank b) : Acyclic edge := by
  have advance {a b : V} (p : TransGen edge a b) :
      time a < time b ∨ time a = time b ∧ rank a < rank b := by
    induction p with
    | single e => exact forward e
    | tail _ e previous =>
      rcases previous with h | ⟨ht, hr⟩ <;> rcases forward e with g | ⟨gt, gr⟩
      · exact Or.inl (Nat.lt_trans h g)
      · exact Or.inl (gt ▸ h)
      · exact Or.inl (ht ▸ g)
      · exact Or.inr ⟨ht.trans gt, Nat.lt_trans hr gr⟩
  intro a p
  rcases advance p with h | ⟨_, h⟩
  · exact Nat.lt_irrefl _ h
  · exact Nat.lt_irrefl _ h

def joined (left right : V → V → Prop) (a b : V) : Prop := left a b ∨ right a b

/-- The copies are embedded in a common vertex type. A switch between the
copies can occur only at a vertex of their intersection. -/
structure Interface (left right : V → V → Prop) where
  boundary : V → Prop
  switchLR : ∀ {a b c}, left a b → right b c → boundary b
  switchRL : ∀ {a b c}, right a b → left b c → boundary b

variable {left right : V → V → Prop}

/-- Only nonempty paths are edges of the interface reachability graph. -/
def Interface.reaches (I : Interface left right) (a b : Subtype I.boundary) : Prop :=
  TransGen left a.val b.val ∨ TransGen right a.val b.val

private theorem path_join_left {a b : V} (h : TransGen left a b) :
    TransGen (joined left right) a b :=
  TransGen.mono (fun _ _ e => Or.inl e) a b h

private theorem path_join_right {a b : V} (h : TransGen right a b) :
    TransGen (joined left right) a b :=
  TransGen.mono (fun _ _ e => Or.inr e) a b h

private theorem path_switchLR (I : Interface left right)
    {a b c : V} (h : TransGen left a b) (e : right b c) : I.boundary b := by
  cases h with
  | single edge => exact I.switchLR edge e
  | tail _ edge => exact I.switchLR edge e

private theorem path_switchRL (I : Interface left right)
    {a b c : V} (h : TransGen right a b) (e : left b c) : I.boundary b := by
  cases h with
  | single edge => exact I.switchRL edge e
  | tail _ edge => exact I.switchRL edge e

/-- A walk with a change of piece passes through the boundary. -/
private theorem mono_or_split (I : Interface left right) {a b : V}
    (h : TransGen (joined left right) a b) :
    TransGen left a b ∨ TransGen right a b ∨
      ∃ k : Subtype I.boundary, TransGen (joined left right) a k.val ∧
        TransGen (joined left right) k.val b := by
  induction h with
  | single e =>
    exact e.elim (fun h => Or.inl (.single h)) (fun h => Or.inr (.inl (.single h)))
  | @tail b c _ e ih =>
    rcases ih with l | r | ⟨k, p, q⟩
    · rcases e with e | e
      · exact Or.inl (l.tail e)
      · exact Or.inr (.inr ⟨⟨b, path_switchLR I l e⟩, path_join_left l, .single (.inr e)⟩)
    · rcases e with e | e
      · exact Or.inr (.inr ⟨⟨b, path_switchRL I r e⟩, path_join_right r, .single (.inl e)⟩)
      · exact Or.inr (.inl (r.tail e))
    · exact Or.inr (.inr ⟨k, p, q.tail e⟩)

/-- Starting at the interface, cut at every change of piece. Store the finished
segments as an interface walk, and a positive monochromatic final segment. -/
private theorem boundary_segments (I : Interface left right)
    (a : Subtype I.boundary) {b : V} (h : TransGen (joined left right) a.val b) :
    ∃ k : Subtype I.boundary, ReflTransGen I.reaches a k ∧
      (TransGen left k.val b ∨ TransGen right k.val b) := by
  induction h with
  | single e =>
    exact ⟨a, .refl, e.elim (fun h => Or.inl (.single h)) (fun h => Or.inr (.single h))⟩
  | @tail b c _ e ih =>
    obtain ⟨k, h, l | r⟩ := ih
    · rcases e with e | e
      · exact ⟨k, h, .inl (l.tail e)⟩
      · exact ⟨⟨b, path_switchLR I l e⟩, h.tail (.inl l), .inr (.single e)⟩
    · rcases e with e | e
      · exact ⟨⟨b, path_switchRL I r e⟩, h.tail (.inr r), .inl (.single e)⟩
      · exact ⟨k, h, .inr (r.tail e)⟩

theorem Interface.acyclic_iff (I : Interface left right)
    (hl : Acyclic left) (hr : Acyclic right) :
    Acyclic (joined left right) ↔ Acyclic I.reaches := by
  constructor
  · intro h a walk
    apply h a.val
    exact TransGen.lift' (r := I.reaches) (p := joined left right) Subtype.val (fun _ _ edge =>
      edge.elim path_join_left path_join_right) a a walk
  · intro h a walk
    rcases mono_or_split I walk with l | r | ⟨b, p, q⟩
    · exact hl a l
    · exact hr a r
    · obtain ⟨k, initial, suffix⟩ := boundary_segments I b (q.trans p)
      exact h b (TransGen.trans_right initial (.single suffix))

/-- Transport edges along a vertex embedding. Parallel witnesses for an edge
have no effect on positive reachability. -/
def imageEdge {A : Type*} (f : A ↪ V) (edge : A → A → Prop) (a b : V) : Prop :=
  ∃ x y, f x = a ∧ f y = b ∧ edge x y

private theorem image_path {A : Type*} (f : A ↪ V) (edge : A → A → Prop)
    {a b : V} (h : TransGen (imageEdge f edge) a b) :
    ∃ x y, f x = a ∧ f y = b ∧ TransGen edge x y := by
  induction h with
  | single h =>
    obtain ⟨x, y, hx, hy, e⟩ := h
    exact ⟨x, y, hx, hy, .single e⟩
  | tail _ h ih =>
    obtain ⟨x, y, hx, hy, p⟩ := ih
    obtain ⟨z, t, hz, ht, e⟩ := h
    have same := f.injective (hy.trans hz.symm)
    subst z
    exact ⟨x, t, hx, ht, p.tail e⟩

theorem image_acyclic {A : Type*} (f : A ↪ V) {edge : A → A → Prop}
    (h : Acyclic edge) : Acyclic (imageEdge f edge) := by
  intro a path
  obtain ⟨x, y, hx, hy, p⟩ := image_path f edge path
  exact h x (f.injective (hx.trans hy.symm) ▸ p)

/-- For an injective gluing represented by two embeddings, the intersection
of their images is the shared boundary. The union introduces only image edges. -/
def embeddedInterface {A B : Type*} (f : A ↪ V) (g : B ↪ V)
    (l : A → A → Prop) (r : B → B → Prop) :
    Interface (imageEdge f l) (imageEdge g r) where
  boundary v := (∃ a, f a = v) ∧ (∃ b, g b = v)
  switchLR := by
    rintro _ _ _ ⟨_, y, _, hy, _⟩ ⟨x, _, hx, _, _⟩
    exact ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
  switchRL := by
    rintro _ _ _ ⟨_, y, _, hy, _⟩ ⟨x, _, hx, _, _⟩
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩

theorem embedded_acyclic_iff {A B : Type*} (f : A ↪ V) (g : B ↪ V)
    {l : A → A → Prop} {r : B → B → Prop} (hl : Acyclic l) (hr : Acyclic r) :
    Acyclic (joined (imageEdge f l) (imageEdge g r)) ↔
      Acyclic (embeddedInterface f g l r).reaches :=
  (embeddedInterface f g l r).acyclic_iff (image_acyclic f hl) (image_acyclic g hr)

end Incidence.InterfacePaths
