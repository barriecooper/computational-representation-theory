module

public import Incidence.Algebraic.Deformation.SlotForms

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms

def inputReadoutDirection : Direction 1 t Unit := (0, fun _ => inputForm t 0)

theorem J_readout_only (p : TupleProgram r t ι) (d : ι → AffineForm r t) (i : ι) :
    J p (0, d) i = (d i).eval p.program.registers := by
  rw [J_apply]
  change formVariation (p.readout i) (d i) p.program.registers (registerDerivative p.program 0) = _
  rw [map_zero]
  simp [formVariation, tangentBasis, Fin.sum_univ_add]

theorem inputReadout_J (p : TupleProgram 1 t Unit) :
    J p inputReadoutDirection () = X 0 := by
  rw [inputReadoutDirection, J_readout_only]
  exact eval_inputForm _ _

end Incidence.ProductWitnessTangent
