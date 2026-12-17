module

public import CRT.Representations.Summands.Evaluation

/-! # All vertex projectors and extended arrows recover the quiver Hom equations -/

@[expose] public section
noncomputable section
namespace Incidence.Summands
open LinearMap Module
namespace Diagram
variable {V E : Type} [Fintype V] [DecidableEq V] {s t : E → V}

structure Data (s t : E → V) where
  F : V → Type
  [add : ∀ v, AddCommGroup (F v)]
  [modV : ∀ v, Module ℂ (F v)]
  [finite : ∀ v, FiniteDimensional ℂ (F v)]
  arrow : ∀ e, F (s e) →ₗ[ℂ] F (t e)

attribute [instance] Data.add Data.modV Data.finite
variable (A B C : Data s t)

abbrev total (A : Data s t) : Rep (V ⊕ E) where
  V := ∀ v, A.F v
  act
    | .inl v => (single ℂ A.F v).comp (LinearMap.proj v)
    | .inr e => (single ℂ A.F (t e)).comp ((A.arrow e).comp (LinearMap.proj (s e)))

def Maps : Submodule ℂ (∀ v, A.F v →ₗ[ℂ] B.F v) where
  carrier := {f | ∀ e x, f (t e) (A.arrow e x) = B.arrow e (f (s e) x)}
  zero_mem' := by intro e x; simp
  add_mem' := by intro f g u v e x; simp [u e x,v e x]
  smul_mem' := by intro a f u e x; simp [u e x]

def assemble : Maps A B →ₗ[ℂ] Hom (total A) (total B) where
  toFun f := ⟨LinearMap.pi fun v => (f.val v).comp (LinearMap.proj v),by
    rintro (v|e) x
    · funext w
      by_cases h : w = v
      · subst w; simp [total]
      · simp [total,h]
    · funext w
      by_cases h : w = t e
      · subst w; simp [total,f.property e]
      · simp [total,h]⟩
  map_add' := by intro f g; ext; rfl
  map_smul' := by intro a f; ext; rfl

def entry (f : Hom (total A) (total B)) (v : V) : A.F v →ₗ[ℂ] B.F v :=
  (LinearMap.proj v).comp (f.val.comp (single ℂ A.F v))

theorem entry_eq (f : Hom (total A) (total B)) (v : V) (x : (total A).V) :
    entry A B f v (x v) = f.val x v := by
  have a := congrFun (f.property (.inl v) x) v
  simpa [entry,total] using a

theorem square (f : Hom (total A) (total B)) : entry A B f ∈ Maps A B := by
  intro e x
  let z := single ℂ A.F (s e) x
  have a := congrFun (f.property (.inr e) z) (t e)
  simpa [entry,total,z] using a

def equivalence : Maps A B ≃ₗ[ℂ] Hom (total A) (total B) :=
  LinearEquiv.ofBijective (assemble A B) (by
    constructor
    · intro f g h
      apply Subtype.ext
      funext v
      apply LinearMap.ext
      intro x
      have e := congrArg (fun u => entry A B u v x) h
      simpa [entry,assemble] using e
    · intro f
      exact ⟨⟨_,square A B f⟩,Subtype.ext (LinearMap.ext fun x => funext fun v =>
        entry_eq A B f v x)⟩)

theorem composition (f : Maps A B) (g : Maps B C) (x : (total A).V) (v : V) :
    (equivalence B C g).val ((equivalence A B f).val x) v = g.val v (f.val v (x v)) := rfl

end Diagram
end Incidence.Summands
