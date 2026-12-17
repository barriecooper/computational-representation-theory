module

public import CRT.Representations.Summands.Probes

/-! # Recovering maps from a probe presentation -/

@[expose] public section
noncomputable section
namespace Incidence.Probes
open CategoryTheory
universe u
variable {k : Type} [Field k] {C : Type u} [Category.{0} C] [Preadditive C] [Linear k C]
  {T J L : Type} {P : T → C} {A B X Y : C}

structure Presents (P : T → C) (d : A ⟶ B) (q : B ⟶ X) : Prop where
  zero : d ≫ q = 0
  lift : ∀ i (f : P i ⟶ X), ∃ b : P i ⟶ B, b ≫ q = f
  factor : ∀ {Z : C} (b : B ⟶ Z), d ≫ b = 0 → ∃! g : X ⟶ Z, q ≫ g = b

variable [Fintype J] [Fintype L] (R : Resolution P A J) (S : Resolution P B L)
  {d : A ⟶ B} {q : B ⟶ X} (H : Presents P d q)

include R S H in
theorem presented (h : Family k P X Y) : ∃! g : X ⟶ Y, post g = h := by
  let b : Family k P B Y :=
    { app := fun i => (h.app i).comp ((post (k := k) (P := P) q).app i)
      natural := by
        intro i j a f
        change h.app i ((a ≫ f) ≫ q) = a ≫ h.app j (f ≫ q)
        rw [Category.assoc,h.natural] }
  have e : d ≫ recover S b = 0 := by
    apply detect (k := k) R
    intro i f
    rw [← Category.assoc,recover_apply]
    change h.app i ((f ≫ d) ≫ q) = _
    simp [H.zero]
  obtain ⟨g,hg,uniq⟩ := H.factor _ e
  refine ⟨g,ext ?_,?_⟩
  · intro i f
    obtain ⟨a,rfl⟩ := H.lift i f
    change (a ≫ q) ≫ g = _
    rw [Category.assoc,hg,recover_apply]
    rfl
  · intro g' eg
    apply uniq
    apply detect (k := k) S
    intro i f
    rw [← Category.assoc,recover_apply]
    exact congrArg (fun z : Family k P X Y => z.app i (f ≫ q)) eg

end Incidence.Probes
