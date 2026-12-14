module

public import CRT.Algebraic.Deformation.Degree
import Mathlib.Combinatorics.Nullstellensatz

/-! Finite observations of indexed product programs. The linear map is the
algebraic first jet at the given coefficient point, with complex inputs and ranks. -/

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial Module MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
noncomputable section

variable {r t b n : ℕ} {ι : Type}

/-- Evaluate each output on the same list of inputs. Repetitions are allowed. -/
def sample (b : ℕ) (ι : Type) (Z : Fin n → Fin r → ℂ) :
    boundedOutputs r b ι →ₗ[ℂ] (Fin n → ι → ℂ) where
  toFun v j i := eval (Z j) (v.val i)
  map_add' u v := by funext j i; exact map_add (eval (Z j)) _ _
  map_smul' c u := by
    funext j i
    change eval (Z j) (c • u.val i) = c • eval (Z j) (u.val i)
    rw [← aeval_eq_eval]
    exact map_smul (aeval (Z j)) _ _

/-- Any product of more than b distinct values per coordinate separates
degree-b output tuples. The same inputs work at every parameter point. -/
theorem sample_grid (S : Finset ℂ) (hs : b < S.card)
    (Z : Fin n → Fin r → ℂ)
    (hz : ∀ x : Fin r → ℂ, (∀ j, x j ∈ S) → ∃ i, Z i = x) :
    Function.Injective (sample b ι Z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply Subtype.ext
  funext i
  apply eq_zero_of_eval_zero_at_prod_finset (v.val i) (fun _ => S)
  · exact fun j => ((degreeOf_le_totalDegree _ j).trans (v.property i)).trans_lt hs
  · intro x hx
    obtain ⟨j,rfl⟩ := hz x hx
    exact congrFun (congrFun hv j) i

theorem separating_batch (r b : ℕ) (ι : Type) :
    ∃ (n : ℕ) (Z : Fin n → Fin r → ℂ), n = (b+1)^r ∧ Function.Injective (sample b ι Z) := by
  classical
  obtain ⟨S,hs⟩ := Infinite.exists_subset_card_eq ℂ (b+1)
  let f := (Fintype.equivFin (Fin r → S)).symm
  refine ⟨_,fun j i => (f j i).val,by simp [hs],
    sample_grid S (by omega) _ ?_⟩
  intro x hx
  refine ⟨f.symm (fun i => ⟨x i,hx i⟩),?_⟩
  funext i
  simp

/-- The coefficient realization has the same degree bound as its variation. -/
def realized (p : TupleProgram r t ι) : boundedOutputs r (2^t) ι :=
  ⟨p.output,fun i => p.program.output_degree_le (p.readout i)⟩

def batchJ (p : TupleProgram r t ι) (Z : Fin n → Fin r → ℂ) :=
  (sample (2^t) ι Z).comp (boundedJ p)

/-- Both components of the dual output commute with input evaluation. -/
theorem sample_jet (p : TupleProgram r t ι) (Z : Fin n → Fin r → ℂ)
    (d : Direction r t ι) (j : Fin n) (i : ι) :
    (sample (2^t) ι Z (realized p) j i, batchJ p Z d j i) =
      (eval (Z j) (dualOutput p d i).fst, eval (Z j) (dualOutput p d i).snd) := by
  rw [dualOutput_fst,← J_eq_dual]
  rfl

variable {Z : Fin n → Fin r → ℂ}

theorem sample_lift_iff (p : TupleProgram r t ι) (hz : Function.Injective (sample (2^t) ι Z))
    (v : boundedOutputs r (2^t) ι) :
    sample (2^t) ι Z v ∈ (batchJ p Z).range ↔ obstruction p v = 0 := by
  rw [← boundedJ_mem_range_iff]
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨d,hz hd⟩
  · rintro ⟨d,rfl⟩
    exact ⟨d,rfl⟩

theorem batch_kernel (p : TupleProgram r t ι) (hz : Function.Injective (sample (2^t) ι Z)) :
    (batchJ p Z).ker = (J p).ker := by
  rw [batchJ,LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hz)]
  ext d
  exact ⟨fun h => congrArg Subtype.val (show boundedJ p d = 0 from h),
    fun h => Subtype.ext (show J p d = 0 from h)⟩

variable [Finite ι]

theorem batch_rank (p : TupleProgram r t ι) (hz : Function.Injective (sample (2^t) ι Z)) :
    finrank ℂ (batchJ p Z).range = finrank ℂ (J p).range := by
  have h := (batchJ p Z).finrank_range_add_finrank_ker
  rw [batch_kernel p hz] at h
  exact Nat.add_right_cancel (h.trans (J p).finrank_range_add_finrank_ker.symm)

/-- Functional dimension is a maximum over finite batches. This uses no
analytic differentiability assumption or restriction on the marked slots. -/
theorem functional_dimension (p : TupleProgram r t ι) :
    IsGreatest {q | ∃ (n : ℕ) (Z : Fin n → Fin r → ℂ), finrank ℂ (batchJ p Z).range = q}
      (finrank ℂ (J p).range) := by
  obtain ⟨n,Z,_,hz⟩ := separating_batch r (2^t) ι
  refine ⟨⟨n,Z,batch_rank p hz⟩,?_⟩
  rintro _ ⟨m,Y,rfl⟩
  rw [batchJ,LinearMap.range_comp,← boundedJ_range_finrank]
  exact Submodule.finrank_map_le _ _

/-- Use only the realizable sample space of the degree box as codomain.
An arbitrary table of sample values can have extra interpolation constraints. -/
def sampledTargetJ (p : TupleProgram r t ι) (Z : Fin n → Fin r → ℂ) :=
  (sample (2^t) ι Z).rangeRestrict.comp (boundedJ p)

theorem sampled_cokernel (p : TupleProgram r t ι) (hz : Function.Injective (sample (2^t) ι Z)) :
    finrank ℂ ((sample (2^t) ι Z).range ⧸ (sampledTargetJ p Z).range) =
      finrank ℂ ((boundedOutputs r (2^t) ι) ⧸ (boundedJ p).range) := by
  let f := sample (2^t) ι Z
  have he : finrank ℂ f.range = finrank ℂ (boundedOutputs r (2^t) ι) :=
    (LinearEquiv.ofInjective f hz).finrank_eq.symm
  have hr : finrank ℂ (sampledTargetJ p Z).range = finrank ℂ (boundedJ p).range := by
    rw [← Submodule.finrank_map_subtype_eq f.range,← LinearMap.range_comp,
      boundedJ_range_finrank]
    exact batch_rank p hz
  have h := (sampledTargetJ p Z).range.finrank_quotient_add_finrank
  rw [hr,he] at h
  exact Nat.add_right_cancel (h.trans (boundedJ p).range.finrank_quotient_add_finrank.symm)

end
end Incidence.ProductWitnessTangent
