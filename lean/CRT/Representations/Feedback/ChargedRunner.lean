module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Group.Defs

/-!
# Charged continuation equivalence

A runner exposes a result and observer together as O. Store accumulated
observer memory in S. A missing edge rejects the word. Successful words
expose only their total and final observation. Use `greatest` to recover
step behaviour from these tests, and `finite_test` for finite carriers.
The only subtraction-like operation is cancellation of a common first fee.
-/

@[expose] public section

namespace Incidence

/-- A deterministic partial machine. Each successful letter names its
increment and successor. The state itself need not be observable. -/
structure ChargedRunner (S L O C : Type) where
  see : S → O
  step : S → L → Option (C × S)

namespace ChargedRunner

variable {S T L O C : Type} (P : ChargedRunner S L O C) (Q : ChargedRunner T L O C)

/-- One round of matching. Disabled edges agree without a dummy price. -/
def Match (R : S → T → Prop) (x : S) (y : T) : Prop :=
  P.see x = Q.see y ∧ ∀ a,
    (P.step x a = none ∧ Q.step y a = none) ∨
    ∃ c u v, P.step x a = some (c,u) ∧ Q.step y a = some (c,v) ∧ R u v

/-- Exact step map, including rejection and every incremental price. -/
def Hom (f : S → T) : Prop :=
  (∀ x, Q.see (f x) = P.see x) ∧
  ∀ x a, Q.step (f x) a = (P.step x a).map (fun z => (z.1,f z.2))

variable [AddMonoid C]

/-- Execute the head first. The empty word always succeeds for free. -/
def view (x : S) : List L → Option (C × O)
  | [] => some (0,P.see x)
  | a :: w => (P.step x a).bind fun z =>
      (view z.2 w).map fun b => (z.1 + b.1,b.2)

/-- External equality includes the successful domain and every prefix
because the caller may supply any finite word. -/
def Same (x : S) (y : T) : Prop := P.view x = Q.view y

/-- Step agreement implies external agreement even without cancellation. -/
theorem sound (R : S → T → Prop) (closed : ∀ x y, R x y → P.Match Q R x y)
    {x y} (h : R x y) : P.Same Q x y := by
  funext w
  induction w generalizing x y with
  | nil => simp [view,(closed x y h).1]
  | cons a w ih =>
    rcases (closed x y h).2 a with ⟨p,q⟩|⟨c,u,v,p,q,r⟩
    · simp [view,p,q]
    · simp only [view,p,q,Option.bind_some,ih r]

/-- A step map preserves and reflects the entire successful domain, total
cost and final observation on every word. -/
theorem Hom.view_eq {P : ChargedRunner S L O C} {Q : ChargedRunner T L O C}
    {f : S → T} (h : P.Hom Q f) (x : S) : P.view x = Q.view (f x) := by
  apply sound P Q (fun s t => f s = t) _ (show f x = f x from rfl)
  rintro s _ rfl
  refine ⟨(h.1 s).symm,fun a => ?_⟩
  rw [h.2]
  cases e : P.step s a with
  | none => exact Or.inl ⟨rfl,rfl⟩
  | some z => exact Or.inr ⟨z.1,z.2,f z.2,rfl,rfl,rfl⟩

/-- Truncate external tests by word length, retaining the empty word at depth zero. -/
def Near (n : ℕ) (x : S) (y : T) : Prop :=
  ∀ w : List L, w.length ≤ n → P.view x w = Q.view y w

/-- Cancellation is needed only for increments actually issued by the
left runner. It suffices that adding such an increment is injective. -/
def Cancels : Prop :=
  ∀ x a c u, P.step x a = some (c,u) → Function.Injective (fun b : C => c + b)

/-- Ordinary left cancellation covers every schedule of charged steps. -/
theorem cancel [IsLeftCancelAdd C] : P.Cancels :=
  fun _ _ _ _ _ _ _ e => add_left_cancel e

private theorem strip {c : C} (h : Function.Injective (fun b : C => c + b))
    (p q : Option (C × O))
    (e : p.map (fun b => (c + b.1,b.2)) = q.map (fun b => (c + b.1,b.2))) :
    p = q := by
  cases p <;> cases q <;> simp_all only [Option.map_none,Option.map_some,
    Option.some.injEq,Prod.mk.injEq,reduceCtorEq]
  exact Prod.ext (h e.1) e.2

/-- A one-letter test fixes the fee before stripping it from longer
tests. This is the refinement step for finite observation horizons. -/
theorem refine_iff (hc : P.Cancels) (n : ℕ) (x : S) (y : T) :
    P.Near Q (n+1) x y ↔ P.Match Q (P.Near Q n) x y := by
  constructor
  · intro h
    refine ⟨by simpa [view] using h [] (by simp),fun a => ?_⟩
    have one := h [a] (by simp)
    cases p : P.step x a with
    | none =>
      cases q : Q.step y a with
      | none => exact Or.inl ⟨rfl,rfl⟩
      | some z => simp [view,p,q] at one
    | some z =>
      obtain ⟨c,u⟩ := z
      cases q : Q.step y a with
      | none => simp [view,p,q] at one
      | some z =>
        obtain ⟨d,v⟩ := z
        simp [view,p,q] at one
        obtain ⟨rfl,_⟩ := one
        refine Or.inr ⟨c,u,v,rfl,rfl,?_⟩
        intro w hw
        apply strip (hc x a c u p)
        simpa only [view,p,q,Option.bind_some] using h (a::w) (by simpa using hw)
  · rintro ⟨see,m⟩ (_|⟨a,w⟩) len
    · simp [view,see]
    · rcases m a with ⟨p,q⟩|⟨c,u,v,p,q,r⟩
      · simp [view,p,q]
      · simp only [view,p,q,Option.bind_some,r w (by simpa using len)]

/-- External residual equality is itself step matching. The one-letter
test identifies the unique successors whose suffixes must agree. -/
theorem greatest (hc : P.Cancels) {x y} (h : P.Same Q x y) :
    P.Match Q (P.Same Q) x y := by
  have m (n : ℕ) := (P.refine_iff Q hc n x y).mp (fun w _ => congrFun h w)
  refine ⟨(m 0).1,fun a => ?_⟩
  rcases (m 0).2 a with disabled|⟨c,u,v,p,q,_⟩
  · exact Or.inl disabled
  refine Or.inr ⟨c,u,v,p,q,?_⟩
  funext w
  apply strip (hc x a c u p)
  simpa only [view,p,q,Option.bind_some] using congrFun h (a::w)

/-- One unchanged refinement round suffices at any depth. -/
theorem fixed (hc : P.Cancels) (n : ℕ)
    (h : ∀ x y, P.Near Q n x y → P.Near Q (n+1) x y) {x y}
    (a : P.Near Q n x y) : P.Same Q x y :=
  P.sound Q _ (fun s t e => (P.refine_iff Q hc n s t).mp (h s t e)) a

open Finset

/-- Finite separating word bound for charged continuations. Each strict
round deletes at least one ordered pair. Depth zero already tests today.
The decision problem is finite when letters are finite and data decidable. -/
theorem finite_test [Fintype S] [Fintype T] (hc : P.Cancels) (x : S) (y : T) :
    P.Same Q x y ↔ P.Near Q (Fintype.card (S × T)) x y := by
  classical
  refine ⟨fun h w _ => congrFun h w,fun h => ?_⟩
  let d := Fintype.card (S × T)
  let pairs (n : ℕ) := univ.filter fun z : S × T => P.Near Q n z.1 z.2
  have sub (n : ℕ) : pairs (n+1) ⊆ pairs n :=
    fun z hz => mem_filter.mpr ⟨mem_univ _,fun w hw =>
      (mem_filter.mp hz).2 w (by omega)⟩
  by_cases hit : ∃ n ≤ d, pairs n ⊆ pairs (n+1)
  · obtain ⟨n,hn,e⟩ := hit
    apply P.fixed Q hc n
    · intro s t a
      exact (mem_filter.mp (e (show (s,t) ∈ pairs n from mem_filter.mpr ⟨mem_univ _,a⟩))).2
    · exact fun w hw => h w (hw.trans hn)
  · have b (n : ℕ) (hn : n ≤ d+1) : (pairs n).card + n ≤ d := by
      induction n with
      | zero => exact card_le_univ _
      | succ n ih =>
        have lt := card_lt_card (show pairs (n+1) ⊂ pairs n from
          ⟨sub n,fun e => hit ⟨n,by omega,e⟩⟩)
        have := ih (by omega)
        omega
    have := b (d+1) le_rfl
    omega

end ChargedRunner
end Incidence
