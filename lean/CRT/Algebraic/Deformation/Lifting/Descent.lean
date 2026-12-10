module

public import CRT.Algebraic.Deformation.Lifting.Framed

@[expose] public section

namespace Incidence.Linearized

variable {R V₁ V₂ V₀ W₁ W₂ W₀ : Type*} [CommRing R]
  [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
  [AddCommGroup V₀] [Module R V₀] [AddCommGroup W₁] [Module R W₁]
  [AddCommGroup W₂] [Module R W₂] [AddCommGroup W₀] [Module R W₀]

/-- Both local spaces are compared to one overlap frame. The squares
include any change of coordinates needed for the second restriction. -/
structure TwoChart (R V₁ V₂ V₀ W₁ W₂ W₀ : Type*) [CommRing R]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    [AddCommGroup V₀] [Module R V₀] [AddCommGroup W₁] [Module R W₁]
    [AddCommGroup W₂] [Module R W₂] [AddCommGroup W₀] [Module R W₀] where
  left : V₁ →ₗ[R] W₁
  right : V₂ →ₗ[R] W₂
  overlap : V₀ →ₗ[R] W₀
  stateLeft : V₁ →ₗ[R] V₀
  stateRight : V₂ →ₗ[R] V₀
  targetLeft : W₁ →ₗ[R] W₀
  targetRight : W₂ →ₗ[R] W₀
  left_square : overlap.comp stateLeft = targetLeft.comp left
  right_square : overlap.comp stateRight = targetRight.comp right

namespace TwoChart

variable (T : TwoChart R V₁ V₂ V₀ W₁ W₂ W₀)

theorem left_commutes (u : V₁) : T.overlap (T.stateLeft u) = T.targetLeft (T.left u) :=
  LinearMap.congr_fun T.left_square u

theorem right_commutes (v : V₂) : T.overlap (T.stateRight v) = T.targetRight (T.right v) :=
  LinearMap.congr_fun T.right_square v

def kernelDifference : (LinearMap.ker T.left × LinearMap.ker T.right) →ₗ[R] LinearMap.ker T.overlap where
  toFun p := ⟨T.stateLeft p.1.val - T.stateRight p.2.val, by
    apply LinearMap.mem_ker.mpr
    rw [map_sub, T.left_commutes, T.right_commutes, LinearMap.mem_ker.mp p.1.property,
      LinearMap.mem_ker.mp p.2.property, map_zero, map_zero, sub_zero]⟩
  map_add' p q := Subtype.ext (by dsimp; simp only [map_add]; abel)
  map_smul' a p := Subtype.ext (by dsimp; simp only [map_smul, smul_sub])

variable {g₁ : W₁} {g₂ : W₂}

def difference (compatible : T.targetLeft g₁ = T.targetRight g₂)
    (u : AffineFeedback.Fibre T.left g₁) (v : AffineFeedback.Fibre T.right g₂) :
    LinearMap.ker T.overlap :=
  ⟨T.stateLeft u.val - T.stateRight v.val, by
    apply LinearMap.mem_ker.mpr
    rw [map_sub, T.left_commutes, T.right_commutes, u.property, v.property, compatible, sub_self]⟩

def differenceClass (compatible : T.targetLeft g₁ = T.targetRight g₂)
    (u : AffineFeedback.Fibre T.left g₁) (v : AffineFeedback.Fibre T.right g₂) :
    LinearMap.ker T.overlap ⧸ LinearMap.range T.kernelDifference :=
  AffineFeedback.forcingClass T.kernelDifference (T.difference compatible u v)

theorem differenceClass_independent (compatible : T.targetLeft g₁ = T.targetRight g₂)
    (u u' : AffineFeedback.Fibre T.left g₁) (v v' : AffineFeedback.Fibre T.right g₂) :
    T.differenceClass compatible u v = T.differenceClass compatible u' v' := by
  apply sub_eq_zero.mp
  change (LinearMap.range T.kernelDifference).mkQ _ - (LinearMap.range T.kernelDifference).mkQ _ = 0
  rw [← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  use (AffineFeedback.fibreEquivKernel T.left u' u, AffineFeedback.fibreEquivKernel T.right v' v)
  apply Subtype.ext
  change T.stateLeft (u.val - u'.val) - T.stateRight (v.val - v'.val) =
    (T.stateLeft u.val - T.stateRight v.val) - (T.stateLeft u'.val - T.stateRight v'.val)
  simp only [map_sub]
  abel

theorem glues_iff (compatible : T.targetLeft g₁ = T.targetRight g₂)
    (u : AffineFeedback.Fibre T.left g₁) (v : AffineFeedback.Fibre T.right g₂) :
    (∃ u' : AffineFeedback.Fibre T.left g₁, ∃ v' : AffineFeedback.Fibre T.right g₂,
      T.stateLeft u'.val = T.stateRight v'.val) ↔ T.differenceClass compatible u v = 0 := by
  constructor
  · rintro ⟨u', v', he⟩
    rw [T.differenceClass_independent compatible u u' v v']
    apply (AffineFeedback.forcingClass_eq_zero_iff _ _).mpr
    refine ⟨⟨0, ?_⟩⟩
    rw [map_zero]
    apply Subtype.ext
    exact (sub_eq_zero.mpr he).symm
  · intro h
    obtain ⟨⟨⟨ku, kv⟩, hk⟩⟩ := (AffineFeedback.forcingClass_eq_zero_iff _ _).mp h
    refine ⟨(AffineFeedback.fibreEquivKernel T.left u).symm (-ku),
      (AffineFeedback.fibreEquivKernel T.right v).symm (-kv), ?_⟩
    have he := congrArg Subtype.val hk
    change T.stateLeft ku.val - T.stateRight kv.val = T.stateLeft u.val - T.stateRight v.val at he
    change T.stateLeft (u.val + -ku.val) = T.stateRight (v.val + -kv.val)
    simp only [map_add, map_neg]
    simpa only [sub_eq_add_neg] using sub_eq_sub_iff_sub_eq_sub.mp he.symm

theorem actual_match_of_overlap_injective (hinj : Function.Injective T.overlap)
    (compatible : T.targetLeft g₁ = T.targetRight g₂)
    (u : AffineFeedback.Fibre T.left g₁) (v : AffineFeedback.Fibre T.right g₂) :
    T.stateLeft u.val = T.stateRight v.val := by
  apply hinj
  rw [T.left_commutes, T.right_commutes, u.property, v.property, compatible]

end TwoChart

end Incidence.Linearized
