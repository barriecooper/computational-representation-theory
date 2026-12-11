module

public import CRT.Algebraic.Deformation.Lifting.HigherDescent

@[expose] public section

namespace Incidence.Linearized.TwoChart

variable {R V₁ V₂ V₀ W₁ W₂ W₀ : Type*} [CommRing R]
  [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
  [AddCommGroup V₀] [Module R V₀] [AddCommGroup W₁] [Module R W₁]
  [AddCommGroup W₂] [Module R W₂] [AddCommGroup W₀] [Module R W₀]
  (T : TwoChart R V₁ V₂ V₀ W₁ W₂ W₀)

/-- Regard the actual two-chart maps as a comparison with zero triple
differential. The pair orientation is the one already used by TwoChart. -/
def higher : HigherDescent R (V₁ × V₂) V₀ V₀ (W₁ × W₂) W₀ where
  state := ⟨T.stateLeft.coprod (-T.stateRight), 0, LinearMap.zero_comp _⟩
  patchTarget := T.left.prodMap T.right
  edgeTarget := T.overlap
  targetDifference := T.targetLeft.coprod (-T.targetRight)
  commutes := by
    apply LinearMap.ext
    intro p
    change T.overlap (T.stateLeft p.1 + -T.stateRight p.2) =
      T.targetLeft (T.left p.1) + -T.targetRight (T.right p.2)
    rw [map_add, map_neg, T.left_commutes, T.right_commutes]

def localComparison (x : T.LocalPairs) : T.higher.LocalLifts :=
  ⟨x.val, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.property)⟩

def correctionsComparison : T.Corrections ≃ₗ[R] T.higher.Corrections where
  toFun d := ⟨(d.1.val, d.2.val), LinearMap.mem_ker.mpr
    (Prod.ext (LinearMap.mem_ker.mp d.1.property) (LinearMap.mem_ker.mp d.2.property))⟩
  invFun d := (⟨d.val.1, LinearMap.mem_ker.mpr
    (congrArg Prod.fst (LinearMap.mem_ker.mp d.property))⟩,
    ⟨d.val.2, LinearMap.mem_ker.mpr (congrArg Prod.snd (LinearMap.mem_ker.mp d.property))⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def overlapComparison : T.higher.Cocycles ≃ₗ[R] LinearMap.ker T.overlap where
  toFun q := ⟨q.val, LinearMap.mem_ker.mpr (congrArg Prod.fst (LinearMap.mem_ker.mp q.property))⟩
  invFun q := ⟨q.val, LinearMap.mem_ker.mpr (Prod.ext (LinearMap.mem_ker.mp q.property) rfl)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem comparison_boundary (d : T.Corrections) :
    T.overlapComparison (T.higher.boundary (T.correctionsComparison d)) =
      T.kernelDifference d :=
  Subtype.ext (sub_eq_add_neg ..).symm

theorem comparison_mismatch (x : T.LocalPairs) :
    T.overlapComparison (T.higher.mismatch (T.localComparison x)) = T.localDifference x :=
  rfl

theorem comparison_range :
    (LinearMap.range T.higher.boundary).map T.overlapComparison.toLinearMap =
      LinearMap.range T.kernelDifference := by
  ext z
  constructor
  · rintro ⟨_, ⟨d, rfl⟩, hz⟩
    obtain ⟨c, rfl⟩ := T.correctionsComparison.surjective d
    exact ⟨c, (T.comparison_boundary c).symm.trans hz⟩
  · rintro ⟨d, rfl⟩
    exact ⟨T.higher.boundary (T.correctionsComparison d), LinearMap.mem_range_self _ _,
      T.comparison_boundary d⟩

def obstructionComparison : T.higher.Obstruction ≃ₗ[R]
    LinearMap.ker T.overlap ⧸ LinearMap.range T.kernelDifference :=
  Submodule.Quotient.equiv _ _ T.overlapComparison T.comparison_range

theorem comparison_connecting (x : T.LocalPairs) :
    T.obstructionComparison
        (T.higher.connecting (T.higher.localTargets.rangeRestrict (T.localComparison x))) =
      T.connecting (T.localTargets.rangeRestrict x) := by
  rw [T.higher.connecting_apply]
  have h : T.localTargets.rangeRestrict x =
      ⟨T.localTargets x, LinearMap.mem_range_self _ _⟩ := rfl
  rw [h, T.connecting_apply]
  change (LinearMap.range T.kernelDifference).mkQ
    (T.overlapComparison (T.higher.mismatch (T.localComparison x))) = _
  rw [T.comparison_mismatch]

end Incidence.Linearized.TwoChart
