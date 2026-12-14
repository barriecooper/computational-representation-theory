module

public import CRT.Algebraic.Deformation.Batch
public import CRT.Algebraic.Deformation.Results.MinimalRanks

/-! One finite experiment separates the marked realizations R and S even
though their polynomial outputs, product minima and slot counts agree. -/

@[expose] public section
namespace Incidence.ProductWitnessTangent

open Module MvPolynomial
noncomputable section

/-- The first component varies by y² and the second stays fixed. -/
def markedTarget : boundedOutputs 2 4 (Fin 2) :=
  ⟨binaryTarget,by
    intro i
    fin_cases i <;> simp [binaryTarget,totalDegree_X_pow]⟩

/-- The same 25 inputs recover both full ranks and the particular obstruction.
The two quotient dimensions use the 30-dimensional sample image, not all 50 entries. -/
theorem common_batch :
    ∃ Z : Fin 25 → Fin 2 → ℂ,
      Function.Injective (sample 4 (Fin 2) Z) ∧
      sample 4 _ Z (realized (binaryWitness false)) =
        sample 4 _ Z (realized (binaryWitness true)) ∧
      finrank ℂ (Direction 2 2 (Fin 2)) = 24 ∧
      ∀ m : Bool,
        finrank ℂ (batchJ (binaryWitness m) Z).range = (if m then 14 else 13) ∧
        finrank ℂ (batchJ (binaryWitness m) Z).ker = (if m then 10 else 11) ∧
        finrank ℂ ((sample 4 (Fin 2) Z).range ⧸
          (sampledTargetJ (binaryWitness m) Z).range) = (if m then 16 else 17) ∧
        (sample 4 _ Z markedTarget ∈ (batchJ (binaryWitness m) Z).range ↔ m = true) := by
  obtain ⟨n,Z,hn,hz⟩ := separating_batch 2 4 (Fin 2)
  subst n
  refine ⟨Z,hz,?_,binaryDirection_finrank,fun m => ?_⟩
  · apply congrArg (sample 4 (Fin 2) Z)
    apply Subtype.ext
    exact (binaryWitness_output false).trans (binaryWitness_output true).symm
  · refine ⟨(batch_rank _ hz).trans (binaryWitness_rank m),?_,
      (sampled_cokernel _ hz).trans (binaryWitness_bounded_cokernel_finrank m),?_⟩
    · rw [batch_kernel _ hz,binaryWitness_kernel_finrank]
    · apply (sample_lift_iff (binaryWitness m) hz markedTarget).trans
      cases m
      · exact iff_of_false binaryWitness_obstructed (by decide)
      · exact iff_of_true binaryWitness_lifts rfl

end
end Incidence.ProductWitnessTangent
