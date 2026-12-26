module

public import CRT.Algebraic.Deformation.Lifting.SharedFactors

/-!
# Mixed programs and regular pencils

Use `paired_slices` for actual programs and `regular_budget_lower` for limits.
-/

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix ProductWitnessTangent ProjectiveProductPrograms
noncomputable section

variable {n k t : ℕ}

private theorem pair_entry (L : Matrix (Fin n) (Double t) ℂ)
    (R : Matrix (Double t) (Fin n) ℂ) (w : Fin t → ℂ) (x y : Fin n) :
    (L * diagonal (repeated w) * R) x y =
      ∑ j, L x j * repeated w j * R j y := by
  rw [Matrix.mul_apply]
  simp only [mul_diagonal]

/-- Compile a common pair of rectangular factors with repeated diagonal weights. -/
theorem paired_slices (T : Tensor n n k) :
    T ∈ Set.range (@tensorOfOutput n n t k) ↔
      ∃ (L : Matrix (Fin n) (Double t) ℂ) (R : Matrix (Double t) (Fin n) ℂ)
        (w : Fin k → Fin t → ℂ), ∀ i, slice T i = L * diagonal (repeated (w i)) * R := by
  rw [show T ∈ Set.range (@tensorOfOutput n n t k) ↔ _ from actual_mixed_iff_paired T]
  constructor
  · rintro ⟨w,u,v,h⟩
    let L : Matrix (Fin n) (Double t) ℂ := fun x => Sum.elim (fun j => u j (Fin.castAdd n x)) (fun j => v j (Fin.castAdd n x))
    let R : Matrix (Double t) (Fin n) ℂ := Sum.elim (fun j y => v j (Fin.natAdd n y)) (fun j y => u j (Fin.natAdd n y))
    refine ⟨L,R,w,fun i => ?_⟩
    ext x y
    rw [pair_entry]
    simp only [slice,h,L,R,Fintype.sum_sum_type,repeated,
      Sum.elim_inl,Sum.elim_inr,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  · rintro ⟨L,R,w,h⟩
    refine ⟨w,fun j => Fin.addCases (fun x => L x (.inl j)) (R (.inr j)),
      fun j => Fin.addCases (fun x => L x (.inr j)) (R (.inl j)),fun i x y => ?_⟩
    change slice T i x y = _
    rw [h,pair_entry]
    simp only [Fintype.sum_sum_type,repeated,
      Sum.elim_inl,Sum.elim_inr,← Finset.sum_add_distrib,Fin.addCases_left,Fin.addCases_right]
    apply Finset.sum_congr rfl
    intros
    ring

/-- A common basis with each simultaneous eigenvalue tuple repeated in pairs.
For a single second slice this is diagonalizability with even multiplicities. -/
def PairedBasis (T : Tensor (t+t) (t+t) k) (b : Fin k → ℂ) : Prop :=
  ∃ (U : Matrix (Fin (t+t)) (Double t) ℂ) (V : Matrix (Double t) (Fin (t+t)) ℂ)
    (z : Fin k → Fin t → ℂ), U * V = 1 ∧ V * U = 1 ∧
      ∀ i, (mixedContraction T b)⁻¹ * slice T i = U * diagonal (repeated (z i)) * V

theorem exact_regular_iff (T : Tensor (t+t) (t+t) k) (b : Fin k → ℂ)
    (hb : IsUnit (mixedContraction T b).det) :
    T ∈ Set.range (@tensorOfOutput (t+t) (t+t) t k) ↔ PairedBasis T b := by
  rw [paired_slices]
  let A := mixedContraction T b
  constructor
  · rintro ⟨L,R,w,h⟩
    let d (j : Fin t) := ∑ i, b i * w i j
    let D := diagonal (repeated d)
    have he : A = L * D * R := by
      ext x y
      change ∑ i, b i * slice T i x y = _
      simp only [h,D,pair_entry,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      cases j <;> simp only [repeated,Sum.elim_inl,Sum.elim_inr,d,Finset.mul_sum,Finset.sum_mul]
      all_goals
        apply Finset.sum_congr rfl
        intros
        ring
    let U := A⁻¹ * L * D
    have hu : U * R = 1 := by
      unfold U
      rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc L,← he,nonsing_inv_mul _ hb]
    have hv := (Matrix.mul_eq_one_comm_of_equiv finSumFinEquiv.symm).mp hu
    have hd (j : Fin t) : d j ≠ 0 := by
      have hi := congrArg (fun M => M (Sum.inl j) (Sum.inl j)) hv
      intro hz
      simp [U,← Matrix.mul_assoc,D,mul_diagonal,repeated,hz] at hi
    refine ⟨U,R,fun i j => (d j)⁻¹ * w i j,hu,hv,fun i => ?_⟩
    have hdiag : D * diagonal (repeated (fun j => (d j)⁻¹ * w i j)) =
        diagonal (repeated (w i)) := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext j
      cases j <;> simp [repeated,hd]
    rw [h]
    unfold U
    rw [Matrix.mul_assoc _ D,hdiag]
    simp only [A,Matrix.mul_assoc]
  · rintro ⟨U,V,z,_,_,h⟩
    refine ⟨A * U,V,z,fun i => ?_⟩
    have he := congrArg (fun M => A * M) (h i)
    simpa only [A,← Matrix.mul_assoc,mul_nonsing_inv _ hb,one_mul] using he

/-- An invertible combination in size twice t forces at least t products even in closure. -/
theorem regular_budget_lower (T : Tensor (t+t) (t+t) k) (b : Fin k → ℂ)
    (hb : IsUnit (mixedContraction T b).det)
    (ht : T ∈ closure (Set.range (@tensorOfOutput (t+t) (t+t) n k))) : t ≤ n := by
  have hc : Continuous (fun S : Tensor (t+t) (t+t) k => mixedContraction S b) :=
    continuous_mixedContraction.comp (continuous_id.prodMk continuous_const)
  have hr : (mixedContraction T b).rank ≤ 2*n := by
    apply closure_minimal _ ((isClosed_matrix_rank_le (2*n)).preimage hc) ht
    rintro _ ⟨p,rfl⟩
    obtain ⟨c,u,v,h⟩ := (actual_mixed_iff_paired _).mp ⟨p,rfl⟩
    exact contraction_rank_of_pairs _ c (fun j x => u j (Fin.castAdd _ x))
      (fun j x => v j (Fin.castAdd _ x)) (fun j y => v j (Fin.natAdd _ y))
      (fun j y => u j (Fin.natAdd _ y)) h b (Nat.zero_le n) (fun j => Fin.elim0 j)
  rw [rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hb),Fintype.card_fin] at hr
  omega

end
end Incidence.BilinearTensor
