module

public import CRT.Homological.Quivers.Results.Diamond.TorComparison
public import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-! A presentation comparison for principal reductions. The equation P v = a w
determines the class of w. All comparison formulas use arbitrary representatives. -/

@[expose] public section

namespace Incidence.DiamondRepresentation.Terminal.Presentation

open CategoryTheory CategoryTheory.MonoidalCategory TensorProduct
open scoped TensorProduct Pointwise
noncomputable section

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

def reduce (a : R) : M →ₗ[R] M ⊗[R] Cyclic a :=
  (TensorProduct.mk R M (Cyclic a)).flip 1

theorem reduce_zero (a : R) (x : M) : reduce a x = 0 ↔ ∃ y, a • y = x := by
  let I : Ideal R := Ideal.span {a}
  change x ⊗ₜ[R] (1 : R ⧸ I) = 0 ↔ _
  rw [← tensorQuotEquivQuotSMul_symm_mk,LinearEquiv.map_eq_zero_iff,
    Submodule.Quotient.mk_eq_zero]
  simp [I,Submodule.ideal_span_singleton_smul,Submodule.mem_smul_pointwise_iff_exists]

theorem reduce_onto (a : R) : Function.Surjective (reduce (M := M) a) := by
  intro x
  let I : Ideal R := Ideal.span {a}
  let e := tensorQuotEquivQuotSMul M I
  obtain ⟨y,hy⟩ := (I • (⊤ : Submodule R M)).mkQ_surjective (e x)
  exact ⟨y,show e.symm ((I • (⊤ : Submodule R M)).mkQ y) = x by rw [hy,e.symm_apply_apply]⟩

theorem reduce_apply (P : M →ₗ[R] N) (a : R) (x : M) :
    P.rTensor (Cyclic a) (reduce a x) = reduce a (P x) :=
  LinearMap.rTensor_tmul _ _ _ _

abbrev CyclesMod (P : M →ₗ[R] N) (a : R) := (P.rTensor (Cyclic a)).ker
abbrev Presented (P : M →ₗ[R] N) := N ⧸ P.range

theorem cycle_lift (P : M →ₗ[R] N) (a : R) (x : CyclesMod P a) :
    ∃ v w, reduce a v = x.val ∧ P v = a • w := by
  obtain ⟨v,hv⟩ := reduce_onto a x.val
  have h : reduce a (P v) = 0 := by rw [← reduce_apply,hv]; exact x.property
  obtain ⟨w,hw⟩ := (reduce_zero _ _).mp h
  exact ⟨v,w,hv,hw.symm⟩

variable [IsDomain R] [Module.IsTorsionFree R N] {P : M →ₗ[R] N} {a : R}

theorem cycle_unique (ha : a ≠ 0) {v v' : M} {w w' : N}
    (hv : reduce a v = reduce a v') (he : P v = a • w) (he' : P v' = a • w') :
    P.range.mkQ w = P.range.mkQ w' := by
  obtain ⟨b,hb⟩ := (reduce_zero a (v-v')).mp (by rw [map_sub,hv,sub_self])
  rw [← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  refine ⟨b,smul_right_injective N ha ?_⟩
  change a • P b = a • (w-w')
  rw [← map_smul,hb,map_sub,he,he',smul_sub]

def killedClass (P : M →ₗ[R] N) (a : R) (x : CyclesMod P a) : Ann a (Presented P) := by
  let v := (cycle_lift P a x).choose
  let w := (cycle_lift P a x).choose_spec.choose
  refine ⟨P.range.mkQ w,?_⟩
  change a • P.range.mkQ w = 0
  rw [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨v,(cycle_lift P a x).choose_spec.choose_spec.2⟩

theorem killedClass_eq (ha : a ≠ 0) (x : CyclesMod P a) {v : M} {w : N}
    (hv : reduce a v = x.val) (he : P v = a • w) :
    (killedClass P a x).val = P.range.mkQ w :=
  cycle_unique ha ((cycle_lift P a x).choose_spec.choose_spec.1.trans hv.symm)
    (cycle_lift P a x).choose_spec.choose_spec.2 he

def cycleEquiv (hP : Function.Injective P) (ha : a ≠ 0) :
    CyclesMod P a ≃ₗ[R] Ann a (Presented P) := by
  let f : CyclesMod P a →ₗ[R] Ann a (Presented P) := {
    toFun := killedClass P a
    map_add' := by
      intro x y
      obtain ⟨v,w,hv,he⟩ := cycle_lift P a x
      obtain ⟨u,z,hu,hz⟩ := cycle_lift P a y
      apply Subtype.ext
      rw [Submodule.coe_add,killedClass_eq ha x hv he,killedClass_eq ha y hu hz,← map_add]
      exact killedClass_eq ha _ (v := v+u) (by rw [map_add,hv,hu]; rfl)
        (by rw [map_add,he,hz,smul_add])
    map_smul' := by
      intro c x
      obtain ⟨v,w,hv,he⟩ := cycle_lift P a x
      apply Subtype.ext
      change _ = c • (killedClass P a x).val
      rw [killedClass_eq ha x hv he,← map_smul]
      exact killedClass_eq ha _ (v := c • v) (by rw [map_smul,hv]; rfl)
        (by rw [map_smul,he,smul_comm])
  }
  refine LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero _).mpr ?_,?_⟩
  · intro x hx
    obtain ⟨v,w,hv,he⟩ := cycle_lift P a x
    have hw := (killedClass_eq ha x hv he).symm.trans (congrArg Subtype.val hx)
    change P.range.mkQ w = 0 at hw
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hw
    obtain ⟨b,hb⟩ := hw
    exact Subtype.ext (hv.symm.trans ((reduce_zero _ _).mpr ⟨b,hP (by rw [map_smul,hb,he])⟩))
  · rintro ⟨y,hy⟩
    obtain ⟨w,rfl⟩ := P.range.mkQ_surjective y
    change a • P.range.mkQ w = 0 at hy
    rw [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hy
    obtain ⟨v,hv⟩ := hy
    have h : reduce a v ∈ CyclesMod P a := by
      rw [LinearMap.mem_ker,reduce_apply,hv]
      exact (reduce_zero _ _).mpr ⟨w,rfl⟩
    exact ⟨⟨_,h⟩,Subtype.ext (killedClass_eq ha _ rfl hv)⟩

theorem cycleEquiv_apply (hP : Function.Injective P) (ha : a ≠ 0)
    (x : CyclesMod P a) {v : M} {w : N} (hv : reduce a v = x.val) (he : P v = a • w) :
    (cycleEquiv hP ha x).val = P.range.mkQ w := killedClass_eq ha x hv he

theorem cycleEquiv_symm (hP : Function.Injective P) (ha : a ≠ 0)
    (y : Ann a (Presented P)) {v : M} {w : N}
    (hw : P.range.mkQ w = y.val) (he : P v = a • w) :
    ((cycleEquiv hP ha).symm y).val = reduce a v := by
  have h : reduce a v ∈ CyclesMod P a := by
    rw [LinearMap.mem_ker,reduce_apply,he]
    exact (reduce_zero _ _).mpr ⟨w,rfl⟩
  exact congrArg Subtype.val ((cycleEquiv hP ha).symm_apply_eq.mpr
    (show y = _ from Subtype.ext (hw.symm.trans
      (cycleEquiv_apply hP ha ⟨_,h⟩ rfl he).symm)))

section Square
variable {M' N' : Type} [AddCommGroup M'] [AddCommGroup N'] [Module R M'] [Module R N']
  {Q : M' →ₗ[R] N'} (F : M →ₗ[R] M') (G : N →ₗ[R] N')
  (sq : Q.comp F = G.comp P)

include sq in
omit [IsDomain R] [Module.IsTorsionFree R N] in
theorem map_relations : P.range ≤ Q.range.comap G := by
  rintro _ ⟨v,rfl⟩
  exact ⟨F v,LinearMap.congr_fun sq v⟩

def mapCycles (sq : Q.comp F = G.comp P) (a : R) :
    CyclesMod P a →ₗ[R] CyclesMod Q a :=
  (F.rTensor (Cyclic a)).restrict (by
    intro x hx
    obtain ⟨v,w,hv,he⟩ := cycle_lift P a ⟨x,hx⟩
    change reduce a v = x at hv
    rw [← hv,reduce_apply,LinearMap.mem_ker,reduce_apply,
      show Q (F v) = G (P v) from LinearMap.congr_fun sq v,he,map_smul]
    exact (reduce_zero _ _).mpr ⟨_,rfl⟩)

include sq in
theorem cycle_natural [Module.IsTorsionFree R N'] (hP : Function.Injective P)
    (hQ : Function.Injective Q) (ha : a ≠ 0) (x : CyclesMod P a) :
    (cycleEquiv hQ ha (mapCycles F G sq a x)).val =
      P.range.mapQ Q.range G (map_relations F G sq) (cycleEquiv hP ha x).val := by
  obtain ⟨v,w,hv,he⟩ := cycle_lift P a x
  rw [cycleEquiv_apply hP ha x hv he]
  apply cycleEquiv_apply hQ ha _ (v := F v) (w := G w)
  · rw [← reduce_apply,hv]; rfl
  · rw [show Q (F v) = G (P v) from LinearMap.congr_fun sq v,he,map_smul]
end Square

section Transition
variable {b r s : R}

/-- A coefficient map sends one to r, with relation multiplier s. -/
def coefficient (h : r*a = b*s) : Cyclic a →ₗ[R] Cyclic b :=
  (Ideal.span {a}).liftQ ((Ideal.span {b}).mkQ.comp (r • LinearMap.id)) (by
    apply Ideal.span_le.mpr
    rintro _ (hx : _ ∈ ({a} : Set R))
    have hx' := Set.mem_singleton_iff.mp hx
    rw [hx']
    rw [SetLike.mem_coe,LinearMap.mem_ker]
    change (Ideal.span {b}).mkQ (r*a) = 0
    rw [h,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,Ideal.mem_span_singleton]
    exact dvd_mul_right _ _)

omit [IsDomain R] in
theorem coefficient_reduce (h : r*a = b*s) (v : M) :
    (coefficient h).lTensor M (reduce a v) = reduce b (r • v) := by
  change v ⊗ₜ[R] ((Ideal.span {b}).mkQ (r*1)) = (r • v) ⊗ₜ[R] (1 : Cyclic b)
  rw [TensorProduct.smul_tmul]
  rfl

def transition (P : M →ₗ[R] N) (h : r*a = b*s) : CyclesMod P a →ₗ[R] CyclesMod P b :=
  ((coefficient h).lTensor M).restrict (by
    intro x hx
    obtain ⟨v,w,hv,he⟩ := cycle_lift P a ⟨x,hx⟩
    change reduce a v = x at hv
    rw [← hv,coefficient_reduce,LinearMap.mem_ker,reduce_apply,map_smul,he,← mul_smul,h,mul_smul]
    exact (reduce_zero _ _).mpr ⟨_,rfl⟩)

theorem transition_apply (hP : Function.Injective P) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : r*a = b*s) (x : CyclesMod P a) :
    (cycleEquiv hP hb (transition P h x)).val = s • (cycleEquiv hP ha x).val := by
  obtain ⟨v,w,hv,he⟩ := cycle_lift P a x
  rw [cycleEquiv_apply hP ha x hv he,← map_smul]
  apply cycleEquiv_apply hP hb _ (v := r • v)
  · rw [← coefficient_reduce h,hv]; rfl
  · rw [map_smul,he,← mul_smul,h,mul_smul]

theorem jet_down (hP : Function.Injective P) {u : R} (hu : u ≠ 0) (m : ℕ)
    (x : CyclesMod P (u^(m+1))) :
    (cycleEquiv hP (pow_ne_zero m hu)
      (transition P (show 1*u^(m+1) = u^m*u by rw [one_mul,pow_succ]) x)).val =
      u • (cycleEquiv hP (pow_ne_zero _ hu) x).val :=
  transition_apply hP (pow_ne_zero _ hu) (pow_ne_zero _ hu) (show 1*u^(m+1) = u^m*u by rw [one_mul,pow_succ]) x

theorem jet_up (hP : Function.Injective P) {u : R} (hu : u ≠ 0) (m : ℕ)
    (x : CyclesMod P (u^m)) :
    (cycleEquiv hP (pow_ne_zero (m+1) hu)
      (transition P (show u*u^m = u^(m+1)*1 by rw [mul_one,pow_succ']) x)).val =
      (cycleEquiv hP (pow_ne_zero _ hu) x).val := by
  rw [transition_apply,one_smul]
end Transition

end
end Incidence.DiamondRepresentation.Terminal.Presentation
