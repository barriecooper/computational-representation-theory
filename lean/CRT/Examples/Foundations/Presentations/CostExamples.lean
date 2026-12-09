module

public import CRT.Foundations.Presentations.Cost
public import CRT.Examples.Foundations.Presentations.Examples

@[expose] public section

namespace Incidence.Examples

def occurrenceWeights : Weights binarySignature := ⟨fun _ => 0, fun _ => 3⟩

private theorem occurrenceWeight_cost (A : Presentation binarySignature) :
    storedCost occurrenceWeights A = 3 * Nat.card (A.Occurrence ()) := by
  let : Unique binarySignature.Label := inferInstanceAs (Unique Unit)
  simp only [storedCost, occurrenceWeights, zero_mul, Finset.sum_const_zero, zero_add,
    Fintype.sum_unique]
  rfl

private theorem repeated_cost (E : Type) [Finite E] :
    storedCost occurrenceWeights (repeated E) = 3 * Nat.card E := by
  exact occurrenceWeight_cost _

/-- A direct count for these examples. When gluing along an identity, every
right-hand representative maps to its specified left-hand representative. -/
private def quotientAlongId {I X : Type} (f : I → X) :
    Quot (SpanIdentification f (id : I → I)) ≃ X where
  toFun := Quot.lift (Sum.elim id f) (by
    intro _ _ identification
    cases identification
    rfl)
  invFun x := Quot.mk _ (.inl x)
  left_inv q := by
    induction q using Quot.inductionOn with
    | _ z =>
      cases z with
      | inl x => rfl
      | inr i => exact Quot.sound (.glue i)
  right_inv _ := rfl

private theorem pushout_along_id_cost {I X : Type} [Finite I] [Finite X]
    (f : Hom (repeated I).toDiagram (repeated X).toDiagram) :
    storedCost occurrenceWeights (Pushout.presentation f (Hom.id (repeated I).toDiagram)) =
      3 * Nat.card X := by
  have h : Nat.card ((Pushout.presentation f (Hom.id (repeated I).toDiagram)).Occurrence ()) =
      Nat.card X := Nat.card_congr (quotientAlongId (f.occurrence ()))
  rw [occurrenceWeight_cost, h]

theorem empty_cost : storedCost occurrenceWeights empty = 0 := by
  simp [occurrenceWeight_cost, empty]

theorem fold_strictly_decreases_cost :
    storedCost occurrenceWeights (repeated Unit) < storedCost occurrenceWeights (repeated Bool) := by
  rw [repeated_cost, repeated_cost]
  simp [Nat.card_eq_fintype_card]

theorem noninjective_pushout_strictly_below_sum :
    storedCost occurrenceWeights (Pushout.presentation fold (Hom.id (repeated Bool).toDiagram)) <
      storedCost occurrenceWeights (repeated Unit) + storedCost occurrenceWeights (repeated Bool) := by
  rw [pushout_along_id_cost, repeated_cost, repeated_cost]
  simp [Nat.card_eq_fintype_card]

/-- With two folding legs, both interface elements generate the same pair.
The sole left and right representatives therefore form a single class. -/
theorem two_folds_do_not_get_interface_discount :
    storedCost occurrenceWeights (Pushout.presentation fold fold) +
        storedCost occurrenceWeights (repeated Bool) >
      storedCost occurrenceWeights (repeated Unit) +
        storedCost occurrenceWeights (repeated Unit) := by
  let e : (Pushout.presentation fold fold).Occurrence () ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => Quot.mk _ (.inl ())
      left_inv := by
        intro q
        induction q using Quot.inductionOn with
        | _ z =>
          cases z with
          | inl x =>
            cases x
            rfl
          | inr y =>
            cases y
            exact Quot.sound (.glue false)
      right_inv := fun x => Subsingleton.elim _ x }
  have h : storedCost occurrenceWeights (Pushout.presentation fold fold) = 3 := by
    rw [occurrenceWeight_cost, Nat.card_congr e]
    simp [Nat.card_eq_fintype_card]
  rw [h]
  simp only [repeated_cost]
  simp [Nat.card_eq_fintype_card]

def includeFalse : Hom (repeated Unit).toDiagram (repeated Bool).toDiagram :=
  ⟨fun _ _ => (), fun _ _ => false, fun _ _ _ => rfl⟩

theorem injective_pushout_costs :
    storedCost occurrenceWeights
        (Pushout.presentation includeFalse (Hom.id (repeated Unit).toDiagram)) = 6 ∧
      storedCost occurrenceWeights (repeated Unit) = 3 ∧
      storedCost occurrenceWeights (repeated Bool) = 6 := by
  rw [pushout_along_id_cost, repeated_cost, repeated_cost]
  simp [Nat.card_eq_fintype_card]

theorem injective_pushout_cost_add :
    storedCost occurrenceWeights
        (Pushout.presentation includeFalse (Hom.id (repeated Unit).toDiagram)) +
      storedCost occurrenceWeights (repeated Unit) =
    storedCost occurrenceWeights (repeated Bool) + storedCost occurrenceWeights (repeated Unit) := by
  rw [injective_pushout_costs.1, injective_pushout_costs.2.2]

end Incidence.Examples
