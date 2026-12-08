module

public import CRT.Algebraic.Deformation.Quivers.Transfer

@[expose] public section

namespace Incidence.ProductWitnessQuiver

open Matrix
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms ProductWitnessTangent

/-- An intertwiner between chronological register systems commutes with
their finite path transfers even if the systems have different cutoffs. -/
theorem pathSum_intertwines {S : Type*} [Ring S]
    (A : Matrix (Fin t) (Fin t) S) (B : Matrix (Fin u) (Fin u) S)
    (D : Matrix (Fin u) (Fin t) S) (ha : A ^ t = 0) (hb : B ^ u = 0)
    (h : B * D = D * A) :
    pathSum B * D = D * pathSum A := by
  have hA : (1 - A) * pathSum A = 1 := by
    rw [pathSum, mul_neg_geom_sum, ha, sub_zero]
  have hB : pathSum B * (1 - B) = 1 := by
    rw [pathSum, geom_sum_mul_neg, hb, sub_zero]
  have hc : (1 - B) * D = D * (1 - A) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h]
  calc
    pathSum B * D = (pathSum B * D) * ((1 - A) * pathSum A) := by rw [hA, Matrix.mul_one]
    _ = (pathSum B * (D * (1 - A))) * pathSum A := by simp only [Matrix.mul_assoc]
    _ = D * pathSum A := by rw [← hc, ← Matrix.mul_assoc (pathSum B), hB, Matrix.one_mul]

theorem transfer_intertwines (p : Program r t) (q : Program r u)
    (D : Matrix (Fin u) (Fin t) (Polynomials r))
    (h : propagation q * D = D * propagation p) :
    transfer q * D = D * transfer p :=
  pathSum_intertwines _ _ _ (propagation_pow_eq_zero p) (propagation_pow_eq_zero q) h

/-- State propagation, coefficient injection, and both parts of readout
form a sufficient set of hypotheses for actual coefficient naturality. -/
theorem framed_J (p : TupleProgram r t ι) (q : TupleProgram r u ι)
    (D : Matrix (Fin u) (Fin t) (Polynomials r))
    (d : Direction r t ι) (e : Direction r u ι)
    (hA : propagation q.program * D = D * propagation p.program)
    (hB : injection q.program e.1 = D *ᵥ injection p.program d.1)
    (hC : readoutPropagation q * D = readoutPropagation p)
    (hE : readoutInjection q e.2 = readoutInjection p d.2) :
    J q e = J p d := by
  have hS := transfer_intertwines p.program q.program D hA
  rw [readout_transfer, readout_transfer, hB, hE]
  simp only [mulVec_mulVec]
  rw [hS, ← Matrix.mul_assoc (readoutPropagation q), hC]

end Incidence.ProductWitnessQuiver
