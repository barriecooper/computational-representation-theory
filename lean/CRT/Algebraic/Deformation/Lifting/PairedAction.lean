module

public import CRT.Algebraic.Deformation.Lifting.JointAlgebra

/-!
# Decoding the action in paired coordinates

A fixed linear decoder tests independence and recovers multiplication matrices.
-/

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix Module ProductWitnessTangent ProjectiveProductPrograms Filter Topology
noncomputable section

variable {n k t d : ℕ}

/-- Apply a fixed linear decoder to each member of the ordered list. -/
def columns (R : Sq n →ₗ[ℂ] (Fin d → ℂ)) (v : Fin d → Sq n) : Sq d :=
  Matrix.of fun i j => R (v j) i

/-- The decoded matrix varies continuously with the list. -/
theorem continuous_columns (R : Sq n →ₗ[ℂ] (Fin d → ℂ)) : Continuous (columns R) := by
  apply continuous_matrix
  intro i j
  exact (continuous_apply i).comp (R.continuous_of_finiteDimensional.comp (continuous_apply j))

variable {X : Fin k → Sq n}

theorem PairedChart.factor (p : PairedChart X t) (R : Sq n →ₗ[ℂ] (Fin d → ℂ))
    (v : Fin d → Sq n) (h : ∀ j, v j ∈ joint X) :
    ∃ (D : Matrix (Fin d) (Fin t) ℂ) (Z : Matrix (Fin t) (Fin d) ℂ),
      columns R v = D * Z ∧ ∀ a, columns R (fun j => model p.U p.V a * v j) =
        D * diagonal a * Z := by
  choose z hz using fun j => p.covers _ (h j)
  let L := R.comp (model p.U p.V)
  let D := LinearMap.toMatrix' L
  let Z : Matrix (Fin t) (Fin d) ℂ := Matrix.of fun i j => z j i
  have he (w) : D *ᵥ w = R (model p.U p.V w) := by
    change D.toLin' w = L w
    unfold D; simp
  refine ⟨D,Z,?_,fun a => ?_⟩
  · ext i j
    change R (v j) i = (D *ᵥ z j) i
    rw [he,hz]
  · ext i j
    change R (model p.U p.V a * v j) i = ((D * diagonal a) *ᵥ z j) i
    rw [← hz j,← p.product,← mulVec_mulVec,show diagonal a *ᵥ z j = a * z j by funext i; exact mulVec_diagonal _ _ _,he]

theorem PairedChart.dimension (p : PairedChart X t) (R : Sq n →ₗ[ℂ] (Fin d → ℂ))
    (v : Fin d → Sq n) (h : ∀ j, v j ∈ joint X) (hu : IsUnit (columns R v).det) :
    d ≤ t := by
  obtain ⟨D,Z,he,_⟩ := p.factor R v h
  have hr := (rank_mul_le_left D Z).trans (rank_le_card_width D)
  rw [← he] at hr
  obtain ⟨u,hu'⟩ := (isUnit_iff_isUnit_det _).mpr hu
  rw [← hu',rank_unit,Fintype.card_fin,Fintype.card_fin] at hr
  exact hr

def Doubled (a : Sq n) (L : Sq d) : Prop :=
  a.trace = 2 * L.trace ∧ a.charpoly = L.charpoly ^ 2

theorem PairedChart.doubled {Y : Fin k → Sq (t+t)} (p : PairedChart Y t)
    (R : Sq (t+t) →ₗ[ℂ] (Fin t → ℂ)) (v : Fin t → Sq (t+t))
    (h : ∀ j, v j ∈ joint Y) (hu : IsUnit (columns R v).det)
    (a : Sq (t+t)) (ha : a ∈ joint Y) :
    Doubled a ((columns R v)⁻¹ * columns R (fun j => a * v j)) := by
  obtain ⟨D,Z,he,hp⟩ := p.factor R v h
  obtain ⟨z,rfl⟩ := p.covers _ ha
  let B := (columns R v)⁻¹ * D
  have hzb : Z * B = 1 := by
    apply mul_eq_one_comm.mp
    unfold B
    rw [Matrix.mul_assoc,← he,nonsing_inv_mul _ hu]
  have hl : (columns R v)⁻¹ * columns R (fun j => model p.U p.V z * v j) =
      B * diagonal z * Z := by rw [hp]; simp only [B,Matrix.mul_assoc]
  rw [hl]
  change Doubled (p.U * diagonal (repeated z) * p.V) _
  constructor
  · rw [trace_mul_comm _ p.V,← Matrix.mul_assoc,p.vu,Matrix.one_mul,trace_diagonal,
      trace_mul_comm _ Z,← Matrix.mul_assoc,hzb,Matrix.one_mul,trace_diagonal,
      Fintype.sum_sum_type,two_mul]
    rfl
  · have hc : Fintype.card (Double t) = Fintype.card (Fin (t+t)) := by simp [Double]
    rw [charpoly_mul_comm_of_le _ p.V hc.le,hc,tsub_self,pow_zero,one_mul,
      ← Matrix.mul_assoc,p.vu,Matrix.one_mul,charpoly_diagonal,
      charpoly_mul_comm _ Z,← Matrix.mul_assoc,hzb,Matrix.one_mul,charpoly_diagonal,
      Fintype.prod_sum_type,pow_two]
    rfl

end
end Incidence.BilinearTensor
