module

public import CRT.Homological.Quivers.Results.Diamond.PrincipalCycles
public import CRT.Algebraic.Deformation.Lifting.PencilPresentation
public import CRT.Algebraic.Deformation.Lifting.PencilTransport
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

namespace Incidence.BilinearTensor

open Polynomial Matrix Module DiamondRepresentation.Terminal.Presentation
noncomputable section

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (B : Matrix ι ι K)

theorem pencil_injective : Function.Injective B.charmatrix.mulVecLin :=
  Matrix.mulVec_injective_of_det_ne_zero (M := B.charmatrix) B.charpoly_monic.ne_zero

abbrev primaryJet (z : K) (m : ℕ) := Module.End.genEigenspace B.toLin' z m

theorem pencil_primary_action (z : K) (m : ℕ) (v : ι → K) :
    (X-C z)^m • pencilConst B v = pencilConst B (((B.toLin' - z • 1)^m) v) := by
  rw [pencilConst_action, map_pow,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,
    ← Matrix.toLin'_apply,toLin'_pow,map_sub,map_smul,Matrix.toLin'_one]
  rfl

def primaryAnn (z : K) (m : ℕ) :
    primaryJet B z m ≃ₗ[K] Ann ((X-C z)^m) (PencilCoker B) := by
  let e := pencilPresentation B
  refine e.ofSubmodules _ ((Ann ((X-C z)^m) (PencilCoker B)).restrictScalars K) ?_
  ext y
  obtain ⟨v,rfl⟩ := e.surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,Module.End.mem_genEigenspace_nat,
    LinearMap.mem_ker]
  change _ ↔ (X-C z)^m • pencilConst B v = 0
  rw [pencil_primary_action]
  exact (e.map_eq_zero_iff).symm

abbrev pencilCycles (z : K) (m : ℕ) := CyclesMod B.charmatrix.mulVecLin ((X-C z)^m)

def pencilCycleEquiv (z : K) (m : ℕ) :
    pencilCycles B z m ≃ₗ[K] primaryJet B z m :=
  ((cycleEquiv (pencil_injective B) (pow_ne_zero m (X_sub_C_ne_zero z))).restrictScalars K).trans
    (primaryAnn B z m).symm

theorem primary_independent (m : K → ℕ) : iSupIndep (fun z => primaryJet B z (m z)) :=
  (Module.End.independent_maxGenEigenspace B.toLin').mono fun z => Module.End.genEigenspace_le_maximal B.toLin' z _

theorem pencil_cycle_bound (z : K) (m : ℕ) :
    finrank K (pencilCycles B z m) ≤ B.charpoly.rootMultiplicity z := by
  rw [(pencilCycleEquiv B z m).finrank_eq,← charpoly_toLin']
  exact LinearMap.finrank_genEigenspace_le _ _ _

private theorem eval_power (z : K) (m : ℕ) :
    aeval B.toLin' ((X-C z)^m) = (B.toLin' - z • 1)^m := by
  rw [map_pow,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one]

/-- Bézout removes the factor prime to the chosen centre on every primary vector. -/
theorem primary_of_annihilator {p : K[X]} (hp : p ≠ 0) (h : aeval B.toLin' p = 0)
    (z : K) : Module.End.maxGenEigenspace B.toLin' z ≤ primaryJet B z (p.rootMultiplicity z) := by
  intro x hx
  obtain ⟨k,hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
  obtain ⟨q,hq,hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp z
  have hc : IsCoprime ((X-C z)^k) q :=
    ((irreducible_X_sub_C z).coprime_iff_not_dvd.mpr hn).pow_left
  obtain ⟨a,b,hab⟩ := hc
  let r := (X-C z)^p.rootMultiplicity z
  have he : r = r*a*(X-C z)^k + b*p := by
    calc
      r = r*(a*(X-C z)^k+b*q) := by rw [hab,mul_one]
      _ = _ := by rw [show p = r*q from hq]; ring
  rw [Module.End.mem_genEigenspace_nat,LinearMap.mem_ker,← eval_power]
  change (aeval B.toLin' r) x = 0
  rw [he,map_add,map_mul,map_mul,map_mul,h,mul_zero,add_zero,mul_apply_eq_comp,eval_power B z k,hk,map_zero]

theorem pencil_saturation [IsAlgClosed K] (p : K[X]) (hp : p ≠ 0) :
    aeval B p = 0 ↔ ∀ z, finrank K (pencilCycles B z (p.rootMultiplicity z)) =
      B.charpoly.rootMultiplicity z := by
  have hh : aeval B p = 0 ↔ aeval B.toLin' p = 0 := by
    change _ ↔ aeval (Matrix.toLinAlgEquiv' B) p = 0
    rw [aeval_algHom_apply,← map_zero (Matrix.toLinAlgEquiv' (R := K) (n := ι)), EmbeddingLike.apply_eq_iff_eq]
  rw [hh]
  simp_rw [(pencilCycleEquiv B _ _).finrank_eq,← charpoly_toLin' B,
    ← LinearMap.finrank_maxGenEigenspace_eq]
  constructor
  · intro h z
    exact congrArg (fun S : Submodule K (ι → K) => finrank K S)
      (le_antisymm (Module.End.genEigenspace_le_maximal B.toLin' z _) (primary_of_annihilator B hp h z))
  · intro h
    apply LinearMap.ker_eq_top.mp
    apply top_unique
    rw [← Module.End.iSup_maxGenEigenspace_eq_top B.toLin']
    apply iSup_le
    intro z
    rw [← Submodule.eq_of_le_of_finrank_le (Module.End.genEigenspace_le_maximal B.toLin' z _)
      (h z).ge]
    intro v hv
    rw [Module.End.mem_genEigenspace_nat,LinearMap.mem_ker] at hv
    obtain ⟨q,hq,_⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp z
    rw [LinearMap.mem_ker,hq,mul_comm,map_mul,mul_apply_eq_comp,eval_power,hv,map_zero]

theorem square_jet_bound {p : K[X]} (hs : B.charpoly = p^2) (z : K) (m : ℕ) :
    finrank K (pencilCycles B z m) ≤ 2 * p.rootMultiplicity z := by
  have h := pencil_cycle_bound B z m
  rw [hs,pow_two,rootMultiplicity_mul (by rw [← pow_two,← hs]; exact B.charpoly_monic.ne_zero),
    ← two_mul] at h
  exact h

/-- All centres, including nonroots. No splitting data is an input. -/
theorem regular_jet_minimum {t : ℕ} (T : Tensor (t+t) (t+t) 2) (L : Sq 2) (hl : IsUnit L)
    (hb : IsUnit (mixedContraction T (L 0)).det) :
    let A := (mixedContraction T (L 0))⁻¹ * mixedContraction T (L 1)
    IsLeast {k | T ∈ closure (Set.range (@tensorOfOutput (t+t) (t+t) k 2))} t ↔
      ∃ p : ℂ[X], p.Monic ∧ p.natDegree = t ∧ A.charpoly = p^2 ∧
        ∀ z, finrank ℂ (pencilCycles A z (p.rootMultiplicity z)) = 2 * p.rootMultiplicity z := by
  intro A
  have h : IsLeast {k | T ∈ closure (Set.range (@tensorOfOutput (t+t) (t+t) k 2))} t ↔
      T ∈ closure (Set.range (@tensorOfOutput (t+t) (t+t) t 2)) :=
    ⟨fun h => h.1,fun h => ⟨h,fun _ hk => regular_budget_lower T _ hb hk⟩⟩
  refine h.trans ((regular_border_pencil_iff T L hl hb).trans ?_)
  refine exists_congr fun p => and_congr_right fun hm => and_congr_right fun _ =>
    and_congr_right fun hs => ?_
  change aeval A p = 0 ↔ _
  change A.charpoly = p^2 at hs
  rw [pencil_saturation A p hm.ne_zero]
  simp only [hs,pow_two,rootMultiplicity_mul (mul_ne_zero hm.ne_zero hm.ne_zero),two_mul]

end
end Incidence.BilinearTensor
