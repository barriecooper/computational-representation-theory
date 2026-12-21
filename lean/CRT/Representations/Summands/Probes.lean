module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Finite split density for a full family of probes

Restricted Yoneda reconstruction asks whether observing arrows out of the chosen probes
suffices to recover a map. The finite identity expansion at the source gives an explicit
inverse. Naturality must hold for every arrow between probes, including repeated probe types.
-/

@[expose] public section
noncomputable section
namespace Incidence.Probes
open CategoryTheory CategoryTheory.Preadditive
universe u
variable {k : Type} [Field k] {C : Type u} [Category.{0} C] [Preadditive C] [Linear k C]
  {T J : Type} {P : T → C} {X Y Z : C}

/-- A finite factorization of the identity, allowing repetitions and the empty family. -/
structure Resolution (P : T → C) (X : C) (J : Type) [Fintype J] where
  tag : J → T
  col : ∀ j, P (tag j) ⟶ X
  row : ∀ j, X ⟶ P (tag j)
  total : ∑ j, row j ≫ col j = 𝟙 X

/-- Linear transformations between restricted Hom presheaves. -/
structure Family (k : Type) [Field k] {C : Type u} [Category.{0} C] [Preadditive C]
    [Linear k C] {T : Type} (P : T → C) (X Y : C) where
  app : ∀ i, (P i ⟶ X) →ₗ[k] (P i ⟶ Y)
  natural : ∀ i j (a : P i ⟶ P j) (f : P j ⟶ X), app i (a ≫ f) = a ≫ app j f

/-- Postcompose each probe observation with the proposed arrow. The family records what the arrow
does to incoming maps, without requiring coordinates in the target. -/
def post (g : X ⟶ Y) : Family k P X Y where
  app _ :=
    { toFun := fun f => f ≫ g
      map_add' := fun _ _ => add_comp _ _ _ _ _ _
      map_smul' := fun r f => Linear.smul_comp _ _ _ r f g }
  natural := fun _ _ _ _ => Category.assoc _ _ _

variable [Fintype J] (R : Resolution P X J)
/-- Apply the family to the incoming columns of the identity resolution and sum after the
corresponding rows. The finite sum uses the linear structure on morphisms. -/
def recover (h : Family k P X Y) : X ⟶ Y := ∑ j, R.row j ≫ h.app _ (R.col j)

/-- Precomposition with any probe recovers the prescribed response. Naturality allows the probe
to move through each term of the identity expansion. -/
theorem recover_apply (h : Family k P X Y) (i : T) (f : P i ⟶ X) :
    f ≫ recover R h = h.app i f := by
  have e : ∑ j, (f ≫ R.row j) ≫ R.col j = f := by
    simp only [Category.assoc,← comp_sum,R.total,Category.comp_id]
  calc
    _ = h.app i (∑ j, (f ≫ R.row j) ≫ R.col j) := by
      simp only [recover,comp_sum,map_sum,h.natural]
      simp only [Category.assoc]
    _ = _ := congrArg _ e

theorem recover_post (g : X ⟶ Y) : recover R (post (k := k) g) = g := by
  change ∑ j, R.row j ≫ R.col j ≫ g = g
  simp only [← Category.assoc,← sum_comp,R.total,Category.id_comp]

theorem ext {f g : Family k P X Y} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have a : f.app = g.app := funext fun i => LinearMap.ext (h i)
  cases f
  cases g
  congr

/-- Restricted Yoneda on this pair of objects is bijective given a split resolution of the
source. A compatible family recovers one arrow. Whether it comes from a computational
substitution is a further question. -/
def fullyFaithful : (X ⟶ Y) ≃ Family k P X Y where
  toFun := post
  invFun := recover R
  left_inv := recover_post R
  right_inv h := ext (recover_apply R h)

include R k in
theorem detect {f g : X ⟶ Y} (h : ∀ i (x : P i ⟶ X), x ≫ f = x ≫ g) : f = g := by
  rw [← recover_post (k := k) R f,← recover_post (k := k) R g]
  exact congrArg (recover R) (ext h)

def single (P : T → C) (i : T) : Resolution P (P i) Unit where
  tag _ := i
  col _ := 𝟙 _
  row _ := 𝟙 _
  total := by simp

end Incidence.Probes
