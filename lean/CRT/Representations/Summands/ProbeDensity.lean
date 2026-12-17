module

public import CRT.Representations.Summands.Probes

/-! # Split density by the linear coend universal property -/

@[expose] public section
noncomputable section
namespace Incidence.Probes
open CategoryTheory CategoryTheory.Preadditive
universe u
variable {k : Type} [Field k] {C : Type u} [Category.{0} C] [Preadditive C] [Linear k C]
  {T J : Type} {P : T → C} {X Y Z : C}

structure Realization (k : Type) [Field k] (C : Type u) [Category.{0} C]
    [Preadditive C] [Linear k C] where
  V : C → Type
  [add : ∀ X, AddCommGroup (V X)]
  [modV : ∀ X, Module k (V X)]
  map : ∀ {X Y : C}, (X ⟶ Y) →ₗ[k] V X →ₗ[k] V Y
  unit : ∀ X x, map (𝟙 X) x = x
  comp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) x, map (f ≫ g) x = map g (map f x)

attribute [instance] Realization.add Realization.modV

variable (F : Realization k C) (P X)
  {U : Type} [AddCommGroup U] [Module k U]

structure Balanced (U : Type) [AddCommGroup U] [Module k U] where
  pair : ∀ i, (P i ⟶ X) →ₗ[k] F.V (P i) →ₗ[k] U
  slide : ∀ i j (a : P i ⟶ P j) (f : P j ⟶ X) v,
    pair i (a ≫ f) v = pair j f (F.map a v)

def evaluate : Balanced P X F (F.V X) where
  pair _ := F.map
  slide _ _ := F.comp

variable {F P X}

variable (b : Balanced P X F U) [Fintype J] (R : Resolution P X J)

def expand : F.V X →ₗ[k] U :=
  ∑ j, (b.pair _ (R.col j)).comp (F.map (R.row j))

theorem expand_apply (i : T) (f : P i ⟶ X) (v : F.V (P i)) :
    expand b R (F.map f v) = b.pair i f v := by
  have e : ∑ j, (f ≫ R.row j) ≫ R.col j = f := by
    simp only [Category.assoc,← comp_sum,R.total,Category.comp_id]
  calc
    _ = b.pair i (∑ j, (f ≫ R.row j) ≫ R.col j) v := by
      simp only [expand,LinearMap.sum_apply,LinearMap.comp_apply,map_sum,b.slide,F.comp]
    _ = _ := by rw [e]

theorem total (F : Realization k C) (x : F.V X) :
    ∑ j, F.map (R.col j) (F.map (R.row j) x) = x := by
  simp only [← F.comp,← LinearMap.sum_apply,← map_sum,R.total,F.unit]

include R in
theorem unique (g : F.V X →ₗ[k] U)
    (h : ∀ i (f : P i ⟶ X) v, g (F.map f v) = b.pair i f v) : g = expand b R := by
  apply LinearMap.ext
  intro x
  calc
    _ = g (∑ j, F.map (R.col j) (F.map (R.row j) x)) := congrArg g (total R F x).symm
    _ = _ := by simp only [map_sum,h,expand,LinearMap.sum_apply,LinearMap.comp_apply]

theorem independent {L : Type} [Fintype L] (S : Resolution P X L) :
    expand b R = expand b S := unique b S _ (expand_apply b R)

end Incidence.Probes
