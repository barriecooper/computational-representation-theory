module

public import CRT.Analytic.EML.Results.DiskPower

@[expose] public section

namespace Incidence.EMLCircuit.DiskPowerExamples

theorem at_pi (n : Nat) :
    (diskPower Real.pi le_rfl n).circuit.RepresentsConstantOne scalarOne
      (oneDisk Real.pi) (fun z => z ^ (2 ^ n : Nat)) :=
  (diskPower Real.pi le_rfl n).represents

theorem unit_disk_square :
    let d := diskPower 1 (by linarith [Real.two_le_pi]) 1
    d.circuit.RepresentsConstantOne scalarOne (oneDisk 1) (fun z => z ^ 2) ∧
      d.circuit.dag.storedGateCount = 216 := by
  intro d
  constructor
  · simpa only [pow_one] using d.represents
  · exact d.stored

theorem zero_inside {r : ℝ} (hr : 1 < r) (hπ : r ≤ Real.pi) (n : Nat) :
    (diskPower r hπ n).circuit.eval scalarOne 0 = some 0 := by
  have hz : (0 : ℂ) ∈ oneDisk r := by simpa [oneDisk] using hr
  have h := (diskPower r hπ n).represents.2 0 hz
  have hpow : (0 : ℂ) ^ (2 ^ n : Nat) = 0 := zero_pow (by positivity)
  exact h.trans (congrArg some hpow)

theorem repeated_squaring :
    let d := diskPower Real.pi le_rfl 2
    d.circuit.RepresentsConstantOne scalarOne (oneDisk Real.pi) (fun z => (z * z) * (z * z)) ∧
      d.circuit.dag.storedGateCount = 306 := by
  intro d
  constructor
  · have hp (z : ℂ) : z ^ (2 ^ 2 : Nat) = (z * z) * (z * z) := by ring
    simpa only [hp] using d.represents
  · exact d.stored

theorem no_squaring :
    let d := diskPower Real.pi le_rfl 0
    d.circuit.RepresentsConstantOne scalarOne (oneDisk Real.pi) (fun z => z) ∧
      d.circuit.dag.storedGateCount = 126 := by
  intro d
  constructor
  · simpa only [pow_zero, pow_one] using d.represents
  · exact d.stored

end Incidence.EMLCircuit.DiskPowerExamples
