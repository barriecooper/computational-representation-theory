module

public import CRT.Algebraic.Deformation.Tangent

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open scoped BigOperators

/-- Apply a scalar matrix to a tuple with entries in any complex module. -/
def mix {V : Type*} [AddCommMonoid V] [Module ℂ V] [Fintype ι]
    (A : Matrix κ ι ℂ) : (ι → V) →ₗ[ℂ] (κ → V) :=
  LinearMap.pi fun j => ∑ i, A j i • LinearMap.proj i

@[simp] theorem mix_apply {V : Type*} [AddCommMonoid V] [Module ℂ V] [Fintype ι]
    (A : Matrix κ ι ℂ) (v : ι → V) (j : κ) : mix A v j = ∑ i, A j i • v i := by
  simp [mix]

theorem mix_mul {V : Type*} [AddCommMonoid V] [Module ℂ V] [Fintype ι] [Fintype κ]
    (A : Matrix η κ ℂ) (B : Matrix κ ι ℂ) (v : ι → V) :
    mix (A * B) v = mix A (mix B v) := by
  funext j
  simp only [mix_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

@[simp] theorem mix_one {V : Type*} [AddCommMonoid V] [Module ℂ V] [Fintype ι] [DecidableEq ι]
    (v : ι → V) : mix (1 : Matrix ι ι ℂ) v = v := by
  funext j
  simp [Matrix.one_apply]

def mixReadouts [Fintype ι] (p : TupleProgram r t ι) (A : Matrix κ ι ℂ) :
    TupleProgram r t κ :=
  ⟨p.program, mix A p.readout⟩

def mixDirection [Fintype ι] (A : Matrix κ ι ℂ) : Direction r t ι →ₗ[ℂ] Direction r t κ :=
  (LinearMap.fst ℂ _ _).prod ((mix A).comp (LinearMap.snd ℂ _ _))

private noncomputable def combinedForms (v dv : Fin t → Polynomials r) :
    AffineForm r t × AffineForm r t →ₗ[ℂ] Polynomials r :=
  (∑ i, (LinearMap.proj i).smulRight (basis v i)).coprod
    (∑ i, (LinearMap.proj i).smulRight (tangentBasis dv i))

private theorem combinedForms_apply (f df : AffineForm r t) (v dv : Fin t → Polynomials r) :
    combinedForms v dv (df, f) = formVariation f df v dv := by
  simp [combinedForms, formVariation, AffineForm.eval]

private theorem formVariation_mix [Fintype ι] (A : Matrix κ ι ℂ)
    (f df : ι → AffineForm r t) (v dv : Fin t → Polynomials r) (j : κ) :
    formVariation (mix A f j) (mix A df j) v dv =
      mix A (fun i => formVariation (f i) (df i) v dv) j := by
  classical
  simp only [← combinedForms_apply, mix_apply, ← map_smul, ← map_sum]
  congr 1
  apply Prod.ext
  · change (∑ i, A j i • df i) =
      (LinearMap.fst ℂ (AffineForm r t) (AffineForm r t)) (∑ i, A j i • (df i, f i))
    rw [map_sum]
    simp only [map_smul, LinearMap.fst_apply]
  · change (∑ i, A j i • f i) =
      (LinearMap.snd ℂ (AffineForm r t) (AffineForm r t)) (∑ i, A j i • (df i, f i))
    rw [map_sum]
    simp only [map_smul, LinearMap.snd_apply]

theorem mixReadouts_output [Fintype ι] (p : TupleProgram r t ι) (A : Matrix κ ι ℂ) :
    (mixReadouts p A).output = mix A p.output := by
  funext j
  change (mix A p.readout j).eval p.program.registers = _
  have h := formVariation_mix A (0 : ι → AffineForm r t) p.readout p.program.registers 0 j
  simpa [formVariation, TupleProgram.output, Program.output] using h

theorem J_mixReadouts [Fintype ι] (p : TupleProgram r t ι) (A : Matrix κ ι ℂ) :
    (J (mixReadouts p A)).comp (mixDirection A) = (mix A).comp (J p) := by
  apply LinearMap.ext
  intro d
  funext j
  change J (mixReadouts p A) (d.1, mix A d.2) j = mix A (fun i => J p d i) j
  simp_rw [J_apply]
  exact formVariation_mix A p.readout d.2 p.program.registers (registerDerivative p.program d.1) j

theorem mixDirection_mem_ker [Fintype ι] (p : TupleProgram r t ι) (A : Matrix κ ι ℂ)
    {d : Direction r t ι} (hd : d ∈ LinearMap.ker (J p)) :
    mixDirection A d ∈ LinearMap.ker (J (mixReadouts p A)) := by
  rw [LinearMap.mem_ker] at hd ⊢
  have h := DFunLike.congr_fun (J_mixReadouts p A) d
  change J (mixReadouts p A) (mixDirection A d) = mix A (J p d) at h
  rw [h, hd, map_zero]

noncomputable def mixObstruction [Fintype ι] (p : TupleProgram r t ι) (A : Matrix κ ι ℂ) :
    ObstructionSpace p →ₗ[ℂ] ObstructionSpace (mixReadouts p A) :=
  (LinearMap.range (J p)).liftQ
    ((LinearMap.range (J (mixReadouts p A))).mkQ.comp (mix A)) (by
      rintro _ ⟨d, rfl⟩
      apply LinearMap.mem_ker.mpr
      change Submodule.Quotient.mk (mix A (J p d)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨mixDirection A d, DFunLike.congr_fun (J_mixReadouts p A) d⟩)

theorem mixObstruction_apply [Fintype ι] (p : TupleProgram r t ι) (A : Matrix κ ι ℂ)
    (v : ι → Polynomials r) :
    mixObstruction p A (obstruction p v) = obstruction (mixReadouts p A) (mix A v) :=
  rfl

noncomputable def mixEquiv {V : Type*} [AddCommMonoid V] [Module ℂ V]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) (hl : B * A = 1) (hr : A * B = 1) :
    (ι → V) ≃ₗ[ℂ] (κ → V) where
  __ := mix A
  invFun := mix B
  left_inv v := by
    change mix B (mix A v) = v
    rw [← mix_mul, hl, mix_one]
  right_inv v := by
    change mix A (mix B v) = v
    rw [← mix_mul, hr, mix_one]

noncomputable def mixDirectionEquiv [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) (hl : B * A = 1) (hr : A * B = 1) :
    Direction r t ι ≃ₗ[ℂ] Direction r t κ :=
  (LinearEquiv.refl ℂ _).prodCongr (mixEquiv A B hl hr)

theorem mixRange_map [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p : TupleProgram r t ι) (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (hl : B * A = 1) (hr : A * B = 1) :
    (LinearMap.range (J p)).map ((mixEquiv A B hl hr).toLinearMap) =
      LinearMap.range (J (mixReadouts p A)) := by
  let E : Direction r t ι ≃ₗ[ℂ] Direction r t κ := mixDirectionEquiv A B hl hr
  have hs : (J (mixReadouts p A)).comp E.toLinearMap = (mix A).comp (J p) :=
    J_mixReadouts p A
  have he := congrArg LinearMap.range hs
  rw [LinearMap.range_comp_of_range_eq_top _ E.range, LinearMap.range_comp] at he
  exact he.symm

noncomputable def mixKernelEquiv [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p : TupleProgram r t ι) (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (hl : B * A = 1) (hr : A * B = 1) :
    LinearMap.ker (J p) ≃ₗ[ℂ] LinearMap.ker (J (mixReadouts p A)) := by
  let E : Direction r t ι ≃ₗ[ℂ] Direction r t κ := mixDirectionEquiv A B hl hr
  let F : (ι → Polynomials r) ≃ₗ[ℂ] (κ → Polynomials r) := mixEquiv A B hl hr
  refine E.ofSubmodules _ _ ?_
  ext d
  rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker]
  have h : J (mixReadouts p A) (E (E.symm d)) = F (J p (E.symm d)) :=
    DFunLike.congr_fun (J_mixReadouts p A) (E.symm d)
  rw [E.apply_symm_apply] at h
  rw [h, ← F.map_zero, F.injective.eq_iff]

noncomputable def mixObstructionEquiv [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p : TupleProgram r t ι) (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (hl : B * A = 1) (hr : A * B = 1) :
    ObstructionSpace p ≃ₗ[ℂ] ObstructionSpace (mixReadouts p A) :=
  Submodule.Quotient.equiv _ _ (mixEquiv A B hl hr) (mixRange_map p A B hl hr)

theorem obstruction_mix_eq_zero_iff [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p : TupleProgram r t ι) (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ)
    (hl : B * A = 1) (hr : A * B = 1) (v : ι → Polynomials r) :
    obstruction (mixReadouts p A) (mix A v) = 0 ↔ obstruction p v = 0 := by
  change mixObstructionEquiv p A B hl hr (obstruction p v) = 0 ↔ obstruction p v = 0
  exact (mixObstructionEquiv p A B hl hr).map_eq_zero_iff

end Incidence.ProductWitnessTangent
