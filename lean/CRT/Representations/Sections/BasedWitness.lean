module

public import CRT.Transformations.Reciprocal.Comparison
public import CRT.Representations.Sections.WitnessBudget

@[expose] public section

namespace Incidence.PresentationContraction

open CategoryTheory

universe u v w

/-- A state space with a distinguished compatible point and a fixed finite
basis for its evaluated two-term complex. -/
structure BasedObject (R : Type v) where
  State : Type u
  point : State
  Basis : Type w
  finiteBasis : Fintype Basis
  decidableBasis : DecidableEq Basis
  differential : Matrix Basis Basis R

attribute [instance] BasedObject.finiteBasis BasedObject.decidableBasis

variable {R : Type v} [CommRing R]

/-- Both semantic directions and both chain-level directions are retained.
Each edge's realization certificates are supplied by its constructor. -/
structure BasedWitness (X Y : BasedObject.{u,v,w} R) where
  semantic : X.State ≃ Y.State
  preservesPoint : semantic X.point = Y.point
  evaluated : Comparison X.differential Y.differential

namespace BasedWitness

def identity (X : BasedObject.{u,v,w} R) : BasedWitness X X where
  semantic := Equiv.refl _
  preservesPoint := rfl
  evaluated := Comparison.identity _

def comp {X Y Z : BasedObject.{u,v,w} R} (f : BasedWitness X Y) (g : BasedWitness Y Z) :
    BasedWitness X Z where
  semantic := f.semantic.trans g.semantic
  preservesPoint := by
    change g.semantic (f.semantic X.point) = Z.point
    rw [f.preservesPoint, g.preservesPoint]
  evaluated := f.evaluated.trans g.evaluated

theorem ext_data {X Y : BasedObject.{u,v,w} R} {f g : BasedWitness X Y}
    (h : f.semantic = g.semantic) (he : f.evaluated = g.evaluated) : f = g := by
  cases f
  cases g
  cases h
  cases he
  rfl

instance : Category (BasedObject.{u,v,w} R) where
  Hom := BasedWitness
  id := identity
  comp := comp
  id_comp f := by
    apply ext_data
    · ext x
      rfl
    · exact Comparison.identity_trans f.evaluated
  comp_id f := by
    apply ext_data
    · ext x
      rfl
    · exact Comparison.trans_identity f.evaluated
  assoc f g h := by
    apply ext_data
    · ext x
      rfl
    · exact Comparison.trans_assoc f.evaluated g.evaluated h.evaluated

open Matrix WitnessBudget

/-- Save the current degree-one vector during the forward recursion. On
return apply the reverse degree-zero map to the accumulated homotopy. -/
def runSourceHomotopy (W : Interface (BasedObject.{u,v,w} R)) :
    {X Y : BasedObject.{u,v,w} R} → Path W X Y → (X.Basis → R) → (X.Basis → R)
  | _, _, .nil _, _ => 0
  | _, _, .cons e rest, x =>
    let f := (W.meaning e).evaluated
    f.sourceHomotopy *ᵥ x +
      f.reverse.degreeZero *ᵥ runSourceHomotopy W rest (f.forward.degreeOne *ᵥ x)

theorem runSourceHomotopy_eq (W : Interface (BasedObject.{u,v,w} R))
    {X Y : BasedObject.{u,v,w} R} (p : Path W X Y) (x : X.Basis → R) :
    runSourceHomotopy W p x = p.meaning.evaluated.sourceHomotopy *ᵥ x := by
  induction p with
  | nil =>
    change 0 = (0 : Matrix _ _ R) *ᵥ _
    simp
  | cons e rest ih =>
    simp only [runSourceHomotopy, ih]
    change _ = ((W.meaning e).evaluated.trans rest.meaning.evaluated).sourceHomotopy *ᵥ x
    simp only [Comparison.trans, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]

/-- Count the scalar output additions for the accumulator updates. The
matrix-vector applications have their own separate ledger. -/
def sourceUpdateAdditions (W : Interface (BasedObject.{u,v,w} R)) :
    {X Y : BasedObject.{u,v,w} R} → Path W X Y → ℕ
  | _, _, .nil _ => 0
  | X, _, .cons _ rest => Fintype.card X.Basis + sourceUpdateAdditions W rest

theorem sourceUpdateAdditions_append (W : Interface (BasedObject.{u,v,w} R))
    {X Y Z : BasedObject.{u,v,w} R} (p : Path W X Y) (q : Path W Y Z) :
    sourceUpdateAdditions W (p.append q) =
      sourceUpdateAdditions W p + sourceUpdateAdditions W q := by
  induction p with
  | nil => simp [sourceUpdateAdditions]
  | cons e rest ih => simp [Path.append, sourceUpdateAdditions, ih, Nat.add_assoc]

end BasedWitness
end Incidence.PresentationContraction
