module

public import CRT.Homological.Quivers.Results.Diamond.PrincipalCycles

@[expose] public section

namespace Incidence.DiamondRepresentation.Terminal.Presentation

noncomputable section

variable {R M N M' N' : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M']
  [AddCommGroup N'] [Module R N'] {P : M →ₗ[R] N} {Q : M' →ₗ[R] N'} {u : R}

def truncateJet (P : M →ₗ[R] N) (u : R) (m : ℕ) : CyclesMod P (u^(m+1)) →ₗ[R] CyclesMod P u :=
  transition P (show 1*u^(m+1) = u*u^m by rw [one_mul,pow_succ'])

def Lifts (x : CyclesMod P u) (m : ℕ) := ∃ y, truncateJet P u m y = x

theorem truncate_natural (F : M →ₗ[R] M') (G : N →ₗ[R] N') (sq : Q.comp F = G.comp P)
    (m : ℕ) (x : CyclesMod P (u^(m+1))) :
    mapCycles F G sq u (truncateJet P u m x) =
      truncateJet Q u m (mapCycles F G sq _ x) := by
  obtain ⟨v,w,hv,_⟩ := cycle_lift P _ x
  have h : 1*u^(m+1) = u*u^m := by rw [one_mul,pow_succ']
  apply Subtype.ext
  change F.rTensor _ ((coefficient h).lTensor M x.val) =
    (coefficient h).lTensor M' (F.rTensor _ x.val)
  rw [← hv,coefficient_reduce,reduce_apply,reduce_apply,coefficient_reduce,map_smul]

theorem Lifts.map {x : CyclesMod P u} {m : ℕ} (hx : Lifts x m)
    (F : M →ₗ[R] M') (G : N →ₗ[R] N') (sq : Q.comp F = G.comp P) :
    Lifts (mapCycles F G sq u x) m := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨_,(truncate_natural F G sq m y).symm⟩

variable [IsDomain R] [Module.IsTorsionFree R N]

theorem lifts_iff (hP : Function.Injective P) (hu : u ≠ 0) (x : CyclesMod P u) (m : ℕ) :
    Lifts x m ↔ ∃ w : Presented P, u^m • w = (cycleEquiv hP hu x).val := by
  have hh (y) : (cycleEquiv hP hu (truncateJet P u m y)).val =
      u^m • (cycleEquiv hP (pow_ne_zero (m+1) hu) y).val :=
    transition_apply hP _ _ (show 1*u^(m+1) = u*u^m by rw [one_mul,pow_succ']) y
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,(hh y).symm⟩
  · rintro ⟨w,hw⟩
    have h : w ∈ Ann (u^(m+1)) (Presented P) := by
      change u^(m+1) • w = 0
      rw [pow_succ',mul_smul,hw]
      exact (cycleEquiv hP hu x).property
    let e := cycleEquiv hP (pow_ne_zero (m+1) hu)
    refine ⟨e.symm ⟨w,h⟩,(cycleEquiv hP hu).injective (Subtype.ext ?_)⟩
    rw [hh,e.apply_symm_apply]
    exact hw

theorem mapped_lifts_iff [Module.IsTorsionFree R N'] (hP : Function.Injective P)
    (hQ : Function.Injective Q) (hu : u ≠ 0) (F : M →ₗ[R] M') (G : N →ₗ[R] N')
    (sq : Q.comp F = G.comp P) (x : CyclesMod P u) (m : ℕ) :
    Lifts (mapCycles F G sq u x) m ↔ ∃ w : Presented Q, u^m • w =
      P.range.mapQ Q.range G (map_relations F G sq) (cycleEquiv hP hu x).val := by
  rw [lifts_iff hQ hu,cycle_natural F G sq hP hQ hu]

theorem lifts_reflect [Module.IsTorsionFree R N'] (hP : Function.Injective P)
    (hQ : Function.Injective Q) (hu : u ≠ 0) (F : M →ₗ[R] M') (G : N →ₗ[R] N')
    (sq : Q.comp F = G.comp P) (S : Presented Q →ₗ[R] Presented P)
    (hs : Function.LeftInverse S (P.range.mapQ Q.range G (map_relations F G sq)))
    (x : CyclesMod P u) (m : ℕ) :
    Lifts (mapCycles F G sq u x) m ↔ Lifts x m := by
  refine ⟨?_,fun h => h.map F G sq⟩
  rw [mapped_lifts_iff hP hQ hu,lifts_iff hP hu]
  rintro ⟨w,hw⟩
  exact ⟨S w,by rw [← map_smul,hw,hs _]⟩

abbrev principal (u : R) := LinearMap.mulLeft R u

omit [IsDomain R] in
theorem socleSquare (u : R) :
    (principal (u^2)).comp LinearMap.id = (principal u).comp (principal u) := by
  apply LinearMap.ext; intro x
  simp [principal,pow_two]

def socleMap (u : R) : Presented (principal u) →ₗ[R] Presented (principal (u^2)) :=
  (principal u).range.mapQ _ (principal u) (map_relations _ _ (socleSquare u))

theorem socle_injective (hu : u ≠ 0) : Function.Injective (socleMap u) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y
  obtain ⟨w,rfl⟩ := (principal u).range.mkQ_surjective y
  change (principal (u^2)).range.mkQ (u*w) = 0 → _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  rintro ⟨v,hv⟩
  change u^2*v = u*w at hv
  rw [pow_two,mul_assoc] at hv
  exact ⟨v,mul_left_cancel₀ hu hv⟩

/-- The socle inclusion R/u → R/u² preserves a nonzero cycle but kills its
obstruction to a second-order lift. Thus injectivity does not imply reflection. -/
theorem socle_lift_change (hu : u ≠ 0) (hn : ¬ IsUnit u) :
    ∃ x : CyclesMod (principal u) u, ¬ Lifts x 1 ∧
      mapCycles _ _ (socleSquare u) u x ≠ 0 ∧ Lifts (mapCycles _ _ (socleSquare u) u x) 1 := by
  have hp : Function.Injective (principal u) := fun _ _ h => mul_left_cancel₀ hu h
  have hq : Function.Injective (principal (u^2)) :=
    fun _ _ h => mul_left_cancel₀ (pow_ne_zero 2 hu) h
  have h : reduce u (1 : R) ∈ CyclesMod (principal u) u := by
    rw [LinearMap.mem_ker,reduce_apply]
    exact (reduce_zero _ _).mpr ⟨1,rfl⟩
  let x : CyclesMod (principal u) u := ⟨_,h⟩
  have hx : (cycleEquiv hp hu x).val = (principal u).range.mkQ 1 :=
    cycleEquiv_apply hp hu x (v := 1) rfl rfl
  have h1 : (principal u).range.mkQ 1 ≠ 0 := by
    rw [Submodule.mkQ_apply,Ne,Submodule.Quotient.mk_eq_zero]
    rintro ⟨v,hv⟩
    exact hn (isUnit_iff_dvd_one.mpr ⟨v,hv.symm⟩)
  refine ⟨x,?_,?_,?_⟩
  · rw [lifts_iff hp hu,hx,pow_one]
    rintro ⟨w,hw⟩
    obtain ⟨v,rfl⟩ := (principal u).range.mkQ_surjective w
    apply h1
    rw [← hw,← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨v,rfl⟩
  · intro hy
    have he := cycle_natural _ _ (socleSquare u) hp hq hu x
    rw [hy,map_zero,hx] at he
    exact h1 (socle_injective hu (he.symm.trans (map_zero (socleMap u)).symm))
  · rw [mapped_lifts_iff hp hq hu,hx,pow_one]
    exact ⟨(principal (u^2)).range.mkQ 1,(map_smul _ _ _).symm⟩

end
end Incidence.DiamondRepresentation.Terminal.Presentation
