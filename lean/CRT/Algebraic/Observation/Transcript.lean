module

public import CRT.Algebraic.Geometry.ProjectivePrograms

/-!
# Information, joint acquisition and product cost

Start with `factor` for unrestricted decoding and `thresholds` for
nested scalar tests. The charged bridge `transport` replays a shared
decoder after a single joint conversion, only requiring correctness
on the observation image.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms MvPolynomial
variable {S T U : Type} {n m k t : ℕ}

/-- The target is constant on the fibres of the entire observation. -/
def Determines (o : S → T) (f : S → U) := ∀ x y, o x = o y → f x = f y

/-- Arbitrary decoding on the attainable image is exactly determination. -/
theorem factor (o : S → T) (f : S → U) :
    Determines o f ↔ ∃ d : Set.range o → U, ∀ x, d ⟨o x,x,rfl⟩ = f x := by
  constructor
  · intro h
    refine ⟨fun y => f y.property.choose,fun x => ?_⟩
    exact h _ _ (Set.mem_range_self x (f := o)).choose_spec
  · rintro ⟨d,h⟩ x y e
    rw [← h x,← h y]
    exact congrArg d (Subtype.ext e)

/-- Every output reads the same bank of exactly k products. Encoding
and decoding may each be tuples, with equality only on promised states. -/
def Computes (o : S → Fin n → ℂ) (f : S → Fin m → ℂ) (k : ℕ) :=
  ∃ p : Program n k, ∃ F : Fin m → Polynomials n,
    (∀ i, F i ∈ p.span) ∧ ∀ x i, eval (o x) (F i) = f x i

/-- Charge the entire conversion once. The target decoder may reuse
any converted wire any number of times. -/
theorem transport {o : S → Fin n → ℂ} {p : S → Fin m → ℂ}
    {f : S → Fin k → ℂ} {a b : ℕ} (h : Computes o p a) (g : Computes p f b) :
    Computes o f (a+b) := by
  obtain ⟨u,F,hF,e⟩ := h
  obtain ⟨v,H,hH,d⟩ := g
  obtain ⟨w,_,hw⟩ := replay_substitution u (aeval F) (by simpa using hF) v
  refine ⟨w,fun i => aeval F (H i),fun i => hw _ (hH i),fun x i => ?_⟩
  rw [eval_substitution]
  simpa only [e] using d x i

/-- At budget t one may buy a transcript whose coordinates are among
the individually affordable tests. The converse is not assumed. -/
def Acquires (buy : ℕ → (S → Fin n → ℂ) → Prop) (f : S → U) (t : ℕ) :=
  ∃ o, buy t o ∧ Determines o f

/-- A charged solution implies joint acquisition. This in turn implies
determination by the whole family at every larger information budget. -/
theorem thresholds (tests : ℕ → Set (S → ℂ)) (nested : Monotone tests)
    (buy : ℕ → (S → Fin n → ℂ) → Prop)
    (each : ∀ o, buy t o → ∀ i, (fun x => o x i) ∈ tests t)
    (f : S → Fin m → ℂ) :
    ((∃ o, buy t o ∧ Computes o f k) → Acquires buy f t) ∧
    (Acquires buy f t → ∀ b ≥ t, ∀ x y, (∀ g ∈ tests b, g x = g y) → f x = f y) := by
  constructor
  · rintro ⟨o,h,_,F,_,e⟩
    refine ⟨o,h,fun x y a => ?_⟩
    funext i
    rw [← e x,← e y,a]
  · rintro ⟨o,h,d⟩ b hb x y agree
    exact d x y (funext fun i => agree _ (nested hb (each o h i)))

/-- With independent coordinate purchases, a transcript determines
the sum on the full space exactly when every coordinate was purchased. -/
theorem sumPurchase (s : Finset (Fin n)) :
    Determines (fun x : Fin n → ℂ => fun i : s => x i) (fun x => ∑ i, x i) ↔
      s = Finset.univ := by
  constructor
  · intro h
    apply Finset.eq_univ_of_forall
    intro i
    by_contra hi
    have e := h (fun j => if j = i then 1 else 0) (fun _ => 0) (by
      funext j
      simp [show j.val ≠ i from fun a => hi (a ▸ j.property)])
    simp at e
  · rintro rfl x y e
    exact Finset.sum_congr rfl fun i hi => congrFun e ⟨i,hi⟩

end Incidence.Transcript
