module

public import CRT.Algebraic.Deformation.Lifting.Framed
public import Mathlib.LinearAlgebra.Isomorphisms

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

/-- Local lifts whose targets agree on the overlap. -/
def LocalPairs := LinearMap.ker
  ((T.targetLeft.comp T.left).coprod (-(T.targetRight.comp T.right)))

def localTargets : T.LocalPairs →ₗ[R] W₁ × W₂ :=
  (T.left.prodMap T.right).comp T.LocalPairs.subtype

def localDifference : T.LocalPairs →ₗ[R] LinearMap.ker T.overlap :=
  (T.stateLeft.coprod (-T.stateRight)).comp T.LocalPairs.subtype |>.codRestrict _ fun x => by
    have hx := LinearMap.mem_ker.mp x.property
    change T.targetLeft (T.left x.val.1) + -T.targetRight (T.right x.val.2) = 0 at hx
    apply LinearMap.mem_ker.mpr
    change T.overlap (T.stateLeft x.val.1 + -T.stateRight x.val.2) = 0
    rwa [map_add, map_neg, T.left_commutes, T.right_commutes]

theorem localDifference_mem_range (x : LinearMap.ker T.localTargets) :
    T.localDifference x.val ∈ LinearMap.range T.kernelDifference := by
  have hx := LinearMap.mem_ker.mp x.property
  change (T.left x.val.val.1, T.right x.val.val.2) = (0, 0) at hx
  exact ⟨(⟨_, LinearMap.mem_ker.mpr (congrArg Prod.fst hx)⟩,
    ⟨_, LinearMap.mem_ker.mpr (congrArg Prod.snd hx)⟩), Subtype.ext (sub_eq_add_neg ..)⟩

/-- The connecting map on compatible, locally attainable targets. -/
noncomputable def connecting : LinearMap.range T.localTargets →ₗ[R]
    LinearMap.ker T.overlap ⧸ LinearMap.range T.kernelDifference :=
  ((LinearMap.ker T.localTargets).liftQ
    ((LinearMap.range T.kernelDifference).mkQ.comp T.localDifference)
    (fun x hx => Submodule.Quotient.mk_eq_zero _ |>.mpr
      (localDifference_mem_range T ⟨x, hx⟩))).comp
    T.localTargets.quotKerEquivRange.symm.toLinearMap

theorem connecting_apply (x : T.LocalPairs) :
    T.connecting ⟨T.localTargets x, LinearMap.mem_range_self _ _⟩ =
      (LinearMap.range T.kernelDifference).mkQ (T.localDifference x) := by
  unfold connecting
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

theorem connecting_eq_differenceClass (compatible : T.targetLeft g₁ = T.targetRight g₂)
    (u : AffineFeedback.Fibre T.left g₁) (v : AffineFeedback.Fibre T.right g₂) :
    ∃ h : (g₁, g₂) ∈ LinearMap.range T.localTargets,
      T.connecting ⟨(g₁, g₂), h⟩ = T.differenceClass compatible u v := by
  let x : T.LocalPairs := ⟨(u.val, v.val), by
    apply LinearMap.mem_ker.mpr
    change T.targetLeft (T.left u.val) + -T.targetRight (T.right v.val) = 0
    rw [u.property, v.property, compatible, add_neg_cancel]⟩
  have hx : T.localTargets x = (g₁, g₂) := Prod.ext u.property v.property
  refine ⟨⟨x, hx⟩, ?_⟩
  have he : (⟨(g₁, g₂), ⟨x, hx⟩⟩ : LinearMap.range T.localTargets) =
      ⟨T.localTargets x, LinearMap.mem_range_self _ _⟩ := Subtype.ext hx.symm
  rw [he, T.connecting_apply]
  exact congrArg (LinearMap.range T.kernelDifference).mkQ
    (Subtype.ext (sub_eq_add_neg ..).symm)

/-- Targets of genuinely matching pairs, with codomain the locally attainable targets. -/
def matchingTargets : LinearMap.ker T.localDifference →ₗ[R] LinearMap.range T.localTargets :=
  T.localTargets.rangeRestrict.comp (LinearMap.ker T.localDifference).subtype

theorem range_matchingTargets : LinearMap.range T.matchingTargets = LinearMap.ker T.connecting := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    apply LinearMap.mem_ker.mpr
    change T.connecting ⟨T.localTargets x.val, _⟩ = 0
    rw [T.connecting_apply, LinearMap.mem_ker.mp x.property, map_zero]
  · intro hy
    obtain ⟨x, hx⟩ := y.property
    have ey : y = ⟨T.localTargets x, LinearMap.mem_range_self _ _⟩ := Subtype.ext hx.symm
    rw [ey] at hy ⊢
    have hz := LinearMap.mem_ker.mp hy
    rw [T.connecting_apply] at hz
    obtain ⟨k, hk⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
    let z : T.LocalPairs := ⟨(k.1.val, k.2.val), by
      apply LinearMap.mem_ker.mpr
      change T.targetLeft (T.left k.1.val) + -T.targetRight (T.right k.2.val) = 0
      rw [LinearMap.mem_ker.mp k.1.property, LinearMap.mem_ker.mp k.2.property]
      simp⟩
    have hzd : T.localDifference z = T.localDifference x := by
      rw [← hk]
      exact Subtype.ext (sub_eq_add_neg ..).symm
    have hzt : T.localTargets z = 0 := Prod.ext
      (LinearMap.mem_ker.mp k.1.property) (LinearMap.mem_ker.mp k.2.property)
    refine ⟨⟨x - z, LinearMap.mem_ker.mpr ?_⟩, Subtype.ext ?_⟩
    · rw [map_sub, hzd, sub_self]
    · change T.localTargets (x - z) = T.localTargets x
      rw [map_sub, hzt, sub_zero]

section LaurentControl

variable (R : Type*) [CommRing R]

/-- Laurent polynomials supported in the specified exponents. -/
noncomputable def laurentSupported (S : Set ℤ) : Submodule R (ℤ →₀ R) :=
  ⨅ n : {n : ℤ // n ∉ S}, LinearMap.ker (Finsupp.lapply n.val)

noncomputable abbrev nonnegativeLaurent := laurentSupported R {n | 0 ≤ n}
noncomputable abbrev shiftedLaurent := laurentSupported R {n | n ≤ -2}

/-- The two kernel charts for the degree minus two line bundle, with a
triangular restriction on the left lift of the common constant target. -/
noncomputable def laurentControl :
    TwoChart R (R × nonnegativeLaurent R) (R × shiftedLaurent R)
      (R × (ℤ →₀ R)) R R R where
  left := LinearMap.fst R _ _
  right := LinearMap.fst R _ _
  overlap := LinearMap.fst R _ _
  stateLeft := (LinearMap.fst R _ _).prod
    ((Finsupp.lsingle (-1)).coprod (nonnegativeLaurent R).subtype)
  stateRight := LinearMap.id.prodMap (shiftedLaurent R).subtype
  targetLeft := LinearMap.id
  targetRight := LinearMap.id
  left_square := rfl
  right_square := rfl

theorem laurent_no_match [Nontrivial R] :
    ¬ ∃ u : AffineFeedback.Fibre (laurentControl R).left 1,
        ∃ v : AffineFeedback.Fibre (laurentControl R).right 1,
          (laurentControl R).stateLeft u.val = (laurentControl R).stateRight v.val := by
  rintro ⟨u, v, h⟩
  have hu : u.val.1 = 1 := u.property
  have hz (S : Set ℤ) (x : laurentSupported R S) (hn : (-1 : ℤ) ∉ S) :
      x.val (-1) = 0 :=
    LinearMap.mem_ker.mp ((iInf_le (fun n : {n : ℤ // n ∉ S} =>
      LinearMap.ker (Finsupp.lapply (R := R) n.val)) ⟨-1, hn⟩) x.property)
  have he := congrArg (fun x : R × (ℤ →₀ R) => x.2 (-1)) h
  change ((Finsupp.single (-1 : ℤ) u.val.1 + u.val.2.val : ℤ →₀ R) (-1)) = v.val.2.val (-1) at he
  rw [Finsupp.add_apply, Finsupp.single_eq_same, hu,
    hz _ u.val.2 (by change ¬ (0 : ℤ) ≤ -1; decide),
    hz _ v.val.2 (by change ¬ (-1 : ℤ) ≤ -2; decide), add_zero] at he
  exact one_ne_zero he

theorem laurent_differenceClass_ne_zero [Nontrivial R] :
    (laurentControl R).differenceClass (g₁ := 1) (g₂ := 1) rfl
      ⟨(1, 0), rfl⟩ ⟨(1, 0), rfl⟩ ≠ 0 :=
  fun h => laurent_no_match R (((laurentControl R).glues_iff rfl _ _).mpr h)

end LaurentControl

end TwoChart

end Incidence.Linearized
