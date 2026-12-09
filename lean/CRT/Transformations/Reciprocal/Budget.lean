module

public import CRT.Transformations.Reciprocal.Schedule
public import CRT.Representations.Sections.WitnessBudget

@[expose] public section

namespace Incidence.ReciprocalSchedule

open CategoryTheory WitnessBudget

variable {V R : Type*} [DecidableEq V] [CommRing R]

inductive RegisterCategory (V R : Type*)
  | registers

instance : Category (RegisterCategory V R) where
  Hom _ _ := (Option V → R) → (Option V → R)
  id _ := id
  comp f g := g ∘ f

/-- This edge family interprets the supplied product stages as register maps.
Each edge's transport charge is derived from its operand-bearing schedule. -/
def productInterface : Interface (RegisterCategory V R) where
  Edge _ _ := List V
  meaning keys := fun state =>
    Function.update state none (state none * (keys.map fun k => state (some k)).prod)
  charge keys ledger operation :=
    match ledger, operation with
    | .transport, .mul => (cost (accumulate (R := R) keys)).2.1
    | _, _ => 0

theorem product_edge_run (keys : List V) (state : Option V → R) :
    let point : RegisterCategory V R := .registers
    run (fun _ => none) state (accumulate keys) =
      some ((productInterface (V := V) (R := R)).meaning (X := point) (Y := point) keys state) :=
  run_accumulate _ _ _

theorem product_edge_feasible (keys : List V) :
    let point : RegisterCategory V R := .registers
    let W := productInterface (V := V) (R := R)
    Feasible W (W.meaning (X := point) (Y := point) keys)
      (fun ledger operation => match ledger, operation with
        | .transport, .mul => keys.length
        | _, _ => 0) := by
  dsimp only
  refine ⟨.cons keys (.nil _), ?_, ?_⟩
  · simp [Path.meaning]
  · intro ledger operation
    cases ledger <;> cases operation <;>
      simp [Path.charge, productInterface, cost_accumulate]

end Incidence.ReciprocalSchedule
