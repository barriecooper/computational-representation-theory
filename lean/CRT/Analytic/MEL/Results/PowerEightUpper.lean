module

public import CRT.Analytic.MEL.PowerCircuits

@[expose] public section

namespace Incidence
open Set Complex Polynomial
open scoped ENat Topology

theorem mel_power8_local_upper {x : ℂ} (hx : x ∈ punctured) :
    melClass.LocallyWithin punctured (fun z => z ^ 8) x 2 :=
  mel_power_local_upper (by decide) hx

def melPower8SquareCircuit : MELCircuit (Fin 4) :=
  MELCircuit.chain (fun _ => .mul) (fun _ => 1)

def melPower8SquareAssignment (U : Set ℂ) :
    melPower8SquareCircuit.Assignment U (fun x => x ^ 8) := by
  let a : Fin 4 → ℂ → ℂ := ![id, fun x => x ^ 2, fun x => x ^ 4, fun x => x ^ 8]
  unfold melPower8SquareCircuit
  apply MELCircuit.chain_assignment (fun _ => .mul) (fun _ => 1) a
  · intro v
    fin_cases v
    · exact differentiableOn_id
    · exact differentiableOn_id.pow _
    · exact differentiableOn_id.pow _
    · exact differentiableOn_id.pow _
  · exact fun _ _ => rfl
  · intro i x _
    fin_cases i <;> simp [MELCircuit.ChainStep, a] <;> ring
  · exact fun _ _ => rfl

theorem melPower8SquareCircuit_cost : melPower8SquareCircuit.dag.storedGateCount = 3 :=
  MELCircuit.chain_cost _ _

theorem melPower8SquareAssignment_values (U : Set ℂ) :
    (melPower8SquareAssignment U).value = ![id, fun x => x ^ 2, fun x => x ^ 4, fun x => x ^ 8] := rfl

theorem mel_power8_global_upper (U : Set ℂ) :
    melClass.Within U (fun x => x ^ 8) 3 :=
  ⟨⟨_, melPower8SquareCircuit⟩, ⟨melPower8SquareAssignment U⟩, melPower8SquareCircuit_cost.le⟩

end Incidence
