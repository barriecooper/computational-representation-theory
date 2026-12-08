module

@[expose] public section

namespace Incidence.Instrumentation

def scanWith (stop : Bool) (test : α → σ → Bool × σ) :
    List α → σ → Bool × σ
  | [], state => (!stop, state)
  | a :: as, state =>
    let (ok, next) := test a state
    if ok == stop then (stop, next) else scanWith stop test as next

def filterWith (test : α → σ → Bool × σ) : List α → σ → List α × σ
  | [], state => ([], state)
  | a :: as, state =>
    let (ok, next) := test a state
    let (rest, final) := filterWith test as next
    (if ok then a :: rest else rest, final)

/-- The mathematical results agree and the resulting observation states are related. -/
def ObservationsAgree (rel : σ → τ → Prop) (x : α × σ) (y : α × τ) : Prop :=
  x.1 = y.1 ∧ rel x.2 y.2

theorem scanWith_cons_simulate (stop : Bool) (f : α → σ → Bool × σ)
    (g : β → τ → Bool × τ) (rel : σ → τ → Prop) (a : α) (b : β)
    (as : List α) (bs : List β) (s : σ) (t : τ)
    (head : ObservationsAgree rel (f a s) (g b t))
    (tail : ∀ s t, rel s t → ObservationsAgree rel (scanWith stop f as s)
      (scanWith stop g bs t)) :
    ObservationsAgree rel (scanWith stop f (a :: as) s) (scanWith stop g (b :: bs) t) := by
  rcases hf : f a s with ⟨ok, next⟩
  rcases hg : g b t with ⟨ok', next'⟩
  obtain ⟨eq, related⟩ := head
  simp only [hf, hg] at eq related
  subst ok'
  simp only [scanWith, hf, hg]
  split
  · exact ⟨rfl, related⟩
  · exact tail _ _ related

theorem scanWith_simulate (stop : Bool) (f : α → σ → Bool × σ)
    (g : α → τ → Bool × τ) (rel : σ → τ → Prop)
    (test : ∀ a s t, rel s t → ObservationsAgree rel (f a s) (g a t))
    (xs : List α) (s : σ) (t : τ) (h : rel s t) :
    ObservationsAgree rel (scanWith stop f xs s) (scanWith stop g xs t) := by
  induction xs generalizing s t with
  | nil => exact ⟨rfl, h⟩
  | cons a as ih => exact scanWith_cons_simulate stop f g rel a a as as s t (test a s t h) ih

theorem filterWith_simulate (f : α → σ → Bool × σ) (g : α → τ → Bool × τ)
    (rel : σ → τ → Prop) (test : ∀ a s t, rel s t → ObservationsAgree rel (f a s) (g a t))
    (xs : List α) (s : σ) (t : τ) (h : rel s t) :
    ObservationsAgree rel (filterWith f xs s) (filterWith g xs t) := by
  induction xs generalizing s t with
  | nil => exact ⟨rfl, h⟩
  | cons a as ih =>
    have checked := test a s t h
    obtain ⟨eq, related⟩ := ih _ _ checked.2
    simp only [filterWith, ObservationsAgree]
    exact ⟨by rw [checked.1, eq], related⟩

end Incidence.Instrumentation
