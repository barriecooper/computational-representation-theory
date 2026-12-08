module

public import CRT.Algebraic.Deformation.JointReplay
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms

noncomputable abbrev transportedImage (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) := LinearMap.range (targetResponse source T p)

noncomputable abbrev prefixImage (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) := LinearMap.range (prefixResponse source T p)

noncomputable abbrev jointImage (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) := transportedImage source T p ⊔ prefixImage source T p

theorem jointImage_eq (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) :
    LinearMap.range ((J (replayTuple source T p)).comp (jointDirection T p)) =
      jointImage source T p := by
  rw [joint_J_square, LinearMap.range_coprod, sup_comm]

theorem jointImage_le_full (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) :
    jointImage source T p ≤ LinearMap.range (J (replayTuple source T p)) := by
  rw [← jointImage_eq]
  rintro _ ⟨d, rfl⟩
  exact ⟨jointDirection T p d, rfl⟩

theorem joint_response_zero_iff (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) (dQ : PrefixDirection r s k) (dP : Direction r t ι) :
    jointDirection T p (dQ, dP) ∈ LinearMap.ker (J (replayTuple source T p)) ↔
      prefixResponse source T p dQ = -targetResponse source T p dP := by
  rw [LinearMap.mem_ker, joint_J, add_eq_zero_iff_eq_neg]

noncomputable def forgetFrozenObstruction (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) :
    ((ι → Polynomials s) ⧸ transportedImage source T p) →ₗ[ℂ]
      ((ι → Polynomials s) ⧸ jointImage source T p) :=
  Submodule.factor le_sup_left

noncomputable def forgetJointObstruction (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) :
    ((ι → Polynomials s) ⧸ jointImage source T p) →ₗ[ℂ] ObstructionSpace (replayTuple source T p) :=
  Submodule.factor (jointImage_le_full source T p)

theorem obstruction_comparison_surjective (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) :
    Function.Surjective (forgetFrozenObstruction source T p) ∧
      Function.Surjective (forgetJointObstruction source T p) :=
  ⟨Submodule.factor_surjective le_sup_left, Submodule.factor_surjective (jointImage_le_full source T p)⟩

theorem forgetFrozen_kernel (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) :
    LinearMap.ker (forgetFrozenObstruction source T p) =
      (prefixImage source T p).map (transportedImage source T p).mkQ := by
  unfold forgetFrozenObstruction Submodule.factor
  rw [Submodule.ker_mapQ, Submodule.comap_id]
  change ((transportedImage source T p) ⊔ (prefixImage source T p)).map _ = _
  rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]

theorem forgetJoint_kernel (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) :
    LinearMap.ker (forgetJointObstruction source T p) =
      (LinearMap.range (J (replayTuple source T p))).map (jointImage source T p).mkQ := by
  unfold forgetJointObstruction Submodule.factor
  rw [Submodule.ker_mapQ, Submodule.comap_id]

noncomputable def prefixClassMap (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) :
    prefixImage source T p →ₗ[ℂ] ((ι → Polynomials s) ⧸ transportedImage source T p) :=
  (transportedImage source T p).mkQ.comp (prefixImage source T p).subtype

theorem prefixClass_ker (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) :
    (prefixClassMap source T p).ker =
      (transportedImage source T p).comap (prefixImage source T p).subtype := by
  rw [prefixClassMap, LinearMap.ker_comp, Submodule.ker_mkQ]

theorem prefixClass_range (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) :
    (prefixClassMap source T p).range = (forgetFrozenObstruction source T p).ker := by
  rw [prefixClassMap, LinearMap.range_comp, Submodule.range_subtype, forgetFrozen_kernel]

/-- The new classes supplied by the prefix are its response space modulo
the overlap with transported target responses. -/
noncomputable def relativePrefixEquiv (source : Program s k) (T : Fin r → AffineForm s k)
    (p : TupleProgram r t ι) :
    (↥(prefixImage source T p) ⧸
      (transportedImage source T p).comap (prefixImage source T p).subtype) ≃ₗ[ℂ]
      (forgetFrozenObstruction source T p).ker :=
  (Submodule.quotEquivOfEq _ _ (prefixClass_ker source T p).symm).trans
    ((prefixClassMap source T p).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (prefixClass_range source T p)))

end Incidence.ProductWitnessTangent
