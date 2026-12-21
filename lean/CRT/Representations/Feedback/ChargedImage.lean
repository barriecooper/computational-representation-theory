module

public import CRT.Representations.Feedback.ChargedRunner
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Function

/-!
# Deterministic images of charged runners

Use the range of the external tests as state. Any sufficient surjective
encoding determines a unique map onto this range. For step maps this is
again a step map. The last example explains the cancellation hypothesis.
-/

@[expose] public section
noncomputable section
namespace Incidence.ChargedRunner

variable {S T L O C : Type} (P : ChargedRunner S L O C) (Q : ChargedRunner T L O C)

/-- Fibres must agree on observations and on steps after encoding. -/
def Compatible (f : S → T) : Prop :=
  ∀ x y, f x = f y → P.Match P (fun u v => f u = f v) x y

/-- Choose representatives only to define operations on an inhabited fibre. -/
def descend (f : S → T) (hf : Function.Surjective f) : ChargedRunner T L O C where
  see t := P.see (Function.surjInv hf t)
  step t a := (P.step (Function.surjInv hf t) a).map fun z => (z.1,f z.2)

/-- Every specified representative computes the induced operations. -/
theorem descend_hom (f : S → T) (hf : Function.Surjective f) (h : P.Compatible f) :
    P.Hom (P.descend f hf) f := by
  have m (x : S) := h _ x (Function.surjInv_eq hf (f x))
  refine ⟨fun x => (m x).1,fun x a => ?_⟩
  rcases (m x).2 a with ⟨p,q⟩|⟨c,u,v,p,q,r⟩
  · simp [descend,p,q]
  · simp [descend,p,q,r]

/-- Every exact deterministic implementation respects its own fibres. -/
theorem Hom.compatible {P : ChargedRunner S L O C} {Q : ChargedRunner T L O C}
    {f : S → T} (h : P.Hom Q f) : P.Compatible f := by
  intro x y e
  refine ⟨by rw [← h.1,← h.1,e],fun a => ?_⟩
  have eq := (h.2 x a).symm.trans ((congrArg (fun t => Q.step t a) e).trans (h.2 y a))
  cases p : P.step x a <;> cases q : P.step y a <;> simp [p,q] at eq ⊢
  rename_i u v
  exact ⟨_,_,rfl,v.2,Prod.ext eq.1.symm rfl,eq.2⟩

/-- Put two machines in a single carrier without identifying any states. -/
def union : ChargedRunner (S ⊕ T) L O C where
  see := Sum.elim P.see Q.see
  step := Sum.elim (fun x a => (P.step x a).map fun z => (z.1,Sum.inl z.2))
    (fun y a => (Q.step y a).map fun z => (z.1,Sum.inr z.2))

/-- Left inclusion is exact. -/
theorem left : P.Hom (P.union Q) Sum.inl := ⟨fun _ => rfl,fun _ _ => rfl⟩

/-- Right inclusion is exact. -/
theorem right : Q.Hom (P.union Q) Sum.inr := ⟨fun _ => rfl,fun _ _ => rfl⟩

variable [AddMonoid C]

/-- The canonical state stores precisely one residual. -/
def code (x : S) : Set.range P.view := ⟨P.view x,x,rfl⟩

/-- All canonical states are realised. -/
theorem onto : Function.Surjective P.code := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

/-- The minimal machine on realised tests. Exactness requires cancellation
or another proof of compatibility. -/
def core := P.descend P.code P.onto

/-- The canonical projection both lifts and projects steps at each representative. -/
theorem core_hom (hc : P.Cancels) : P.Hom P.core P.code := by
  apply P.descend_hom
  intro x y e
  have m := P.greatest P hc (show P.Same P x y from congrArg Subtype.val e)
  refine ⟨m.1,fun a => ?_⟩
  rcases m.2 a with h|⟨c,u,v,p,q,r⟩
  · exact Or.inl h
  exact Or.inr ⟨c,u,v,p,q,Subtype.ext r⟩

/-- The common code compares pointed behaviours across carriers. -/
theorem common (x : S) (y : T) :
    (P.union Q).code (.inl x) = (P.union Q).code (.inr y) ↔ P.Same Q x y := by
  rw [Subtype.ext_iff]
  change (P.union Q).view _ = (P.union Q).view _ ↔ P.view x = Q.view y
  rw [← (P.left Q).view_eq x,← (P.right Q).view_eq y]

/-- Query sufficiency alone gives the unique surjective comparison on
realised packets. A decoder may be nonlinear. -/
theorem factor (f : S → T) (hf : Function.Surjective f)
    (h : ∀ x y, f x = f y → P.Same P x y) :
    ∃! g : T → Set.range P.view, Function.Surjective g ∧ ∀ x, g (f x) = P.code x := by
  let g := fun t => P.code (Function.surjInv hf t)
  have comm (x : S) : g (f x) = P.code x :=
    Subtype.ext (h _ x (Function.surjInv_eq hf (f x)))
  refine ⟨g,⟨?_,comm⟩,?_⟩
  · intro z
    obtain ⟨x,rfl⟩ := P.onto z
    exact ⟨f x,comm x⟩
  · intro k hk
    funext t
    obtain ⟨x,rfl⟩ := hf t
    exact (hk.2 x).trans (comm x).symm

/-- Even when an implementation only promises the same external tests,
its realised states map exactly onto the canonical machine. The original
encoding itself need not intertwine transitions between redundant states. -/
theorem external (hc : P.Cancels) (f : S → T) (hf : Function.Surjective f)
    (h : ∀ x, P.Same Q x (f x)) :
    ∃! g : T → Set.range P.view, Function.Surjective g ∧
      (∀ x, g (f x) = P.code x) ∧ Q.Hom P.core g := by
  obtain ⟨g,⟨sur,comm⟩,uniq⟩ := P.factor f hf (by
    intro x y e
    exact (h x).trans ((congrArg Q.view e).trans (h y).symm))
  refine ⟨g,⟨sur,comm,?_,?_⟩,fun k hk => uniq k ⟨hk.1,hk.2.1⟩⟩
  · intro t
    obtain ⟨x,rfl⟩ := hf t
    rw [comm,(P.core_hom hc).1]
    exact (P.greatest Q hc (h x)).1
  · intro t a
    obtain ⟨x,rfl⟩ := hf t
    rw [comm,(P.core_hom hc).2]
    rcases (P.greatest Q hc (h x)).2 a with ⟨p,q⟩|⟨c,u,v,p,q,r⟩
    · simp [p,q]
    obtain ⟨y,rfl⟩ := hf v
    have eq : P.code u = P.code y := Subtype.ext (r.trans (h y).symm)
    simp [p,q,comm,eq]

/-- For a deterministic step image the unique comparison also intertwines steps. -/
theorem comparison (hc : P.Cancels) (f : S → T) (hf : Function.Surjective f)
    (h : P.Hom Q f) :
    ∃! g : T → Set.range P.view, Function.Surjective g ∧
      (∀ x, g (f x) = P.code x) ∧ Q.Hom P.core g :=
  P.external Q hc f hf h.view_eq

/-- An absorbing first payment followed by a recurring bit price. -/
def masked : ChargedRunner (Bool × Bool) Unit Unit ℕ∞ where
  see _ := ()
  step x _ := some ((if x.2 then (if x.1 then 1 else 0) else ⊤),(x.1,true))

private theorem paid (b : Bool) (w : List Unit) :
    ∃ c, masked.view (b,true) w = some (c,()) := by
  induction w with
  | nil => exact ⟨0,rfl⟩
  | cons a w ih =>
    obtain ⟨c,h⟩ := ih
    simp only [view,show masked.step (b,true) a = some ((if b then 1 else 0),(b,true)) from rfl,
      Option.bind_some,h,Option.map_some]
    exact ⟨_,rfl⟩

/-- All words succeed with identical observations and totals at entry,
yet the successors disagree on a one-letter test. -/
theorem masking :
    masked.Same masked (false,false) (true,false) ∧
    ¬ masked.Match masked (masked.Same masked) (false,false) (true,false) := by
  constructor
  · funext w
    cases w with
    | nil => rfl
    | cons a w =>
      obtain ⟨c,p⟩ := paid false w
      obtain ⟨d,q⟩ := paid true w
      simp only [view,show ∀ b, masked.step (b,false) a = some (⊤,(b,true)) from
        fun _ => rfl,Option.bind_some,p,q,Option.map_some,top_add]
  · intro h
    have m := h.2 ()
    simp only [show ∀ b, masked.step (b,false) () = some (⊤,(b,true)) from
      fun _ => rfl] at m
    simp at m
    have e := congrFun (show masked.view (false,true) = masked.view (true,true) from m) [()]
    simp [view,masked] at e

end Incidence.ChargedRunner
