module

public import CRT.Algebraic.Deformation.SharedCorrection

/-!
# Transport of the common correction class

A bridge between two exact sequences determines the missing kernel
isomorphism. For two generators `natural_location` compares the actual
classes under this change of coordinates, including nonzero classes.
-/

@[expose] public section
noncomputable section
namespace Incidence.Extension.Sequence
open LinearMap Correction
variable {K N E Q N' E' Q' : Type} [Field K] [AddCommGroup N] [Module K N]
  [AddCommGroup E] [Module K E] [AddCommGroup Q] [Module K Q]
  [AddCommGroup N'] [Module K N'] [AddCommGroup E'] [Module K E']
  [AddCommGroup Q'] [Module K Q']
  (S : Sequence K Bool N E Q) (T : Sequence K Bool N' E' Q')
  (e : Bridge S.π S.act T.π T.act)

/-- The middle isomorphism sends the included kernel to the included kernel. -/
def onKernel : N →ₗ[K] N' := T.back.comp (e.mid.toLinearMap.comp S.inc)

/-- Exactness makes the choice of retraction immaterial. -/
theorem onKernel_eq (n : N) : T.inc (S.onKernel T e n) = e.mid (S.inc n) :=
  T.recover (x := e.mid (S.inc n)) (by rw [e.proj,S.zero_inc,map_zero])

/-- Kernel coordinates are determined in both directions by the bridge. -/
def kernelEquiv : N ≃ₗ[K] N' :=
  LinearEquiv.ofLinearMap (S.onKernel T e) (T.onKernel S e.symm) (by
    ext t
    apply T.mono
    rw [comp_apply,id_apply,onKernel_eq,onKernel_eq]
    exact e.mid.apply_symm_apply _) (by
    ext t
    apply S.mono
    rw [comp_apply,id_apply,onKernel_eq,onKernel_eq]
    exact e.mid.symm_apply_apply _)

/-- Push kernel coordinates forward and pull the argument back. -/
def changeCorrection : (Q →ₗ[K] N) ≃ₗ[K] (Q' →ₗ[K] N') :=
  e.base.arrowCongr (S.kernelEquiv T e)

/-- Computing in the middle space avoids either chosen retraction. -/
theorem change_apply (x : Q →ₗ[K] N) (q : Q) :
    T.inc (S.changeCorrection T e x (e.base q)) = e.mid (S.inc (x q)) := by
  change T.inc (S.onKernel T e (x (e.base.symm (e.base q)))) = _
  rw [e.base.symm_apply_apply,onKernel_eq]

/-- The change of coordinates intertwines the two homogeneous operators. -/
theorem change_boundary (x : Q →ₗ[K] N) (i : Bool) :
    T.boundary (S.changeCorrection T e x) i = S.changeCorrection T e (S.boundary x i) := by
  ext q
  obtain ⟨q,rfl⟩ := e.base.surjective q
  apply T.mono
  rw [change_apply]
  change T.inc (T.lower i (S.changeCorrection T e x (e.base q)) -
    S.changeCorrection T e x ((T.act i).2 (e.base q))) =
    e.mid (S.inc (S.lower i (x q) - x ((S.act i).2 q)))
  rw [map_sub,← T.left,e.bottom,change_apply,change_apply,e.top,map_sub,← S.left,map_sub]

/-- The inhomogeneous terms obey the same transformation law when
the initial right inverse is pushed along the bridge. -/
theorem change_error {s : Q →ₗ[K] E} (hs : ∀ q, S.π (s q) = q) (i : Bool) :
    T.error (e.push s) i = S.changeCorrection T e (S.error s i) := by
  ext q
  obtain ⟨q,rfl⟩ := e.base.surjective q
  apply T.mono
  rw [change_apply,T.factor (e.section_push hs),S.factor hs,e.bottom]
  simp [Bridge.push,e.top]

/-- Each homogeneous kernel is carried onto the corresponding kernel. -/
theorem change_kernel (i : Bool) :
    (row S.boundary i).ker.map (S.changeCorrection T e).toLinearMap =
      (row T.boundary i).ker := by
  ext h
  obtain ⟨x,rfl⟩ := (S.changeCorrection T e).surjective h
  change (∃ y, y ∈ (row S.boundary i).ker ∧ S.changeCorrection T e y =
    S.changeCorrection T e x) ↔ T.boundary (S.changeCorrection T e x) i = 0
  rw [change_boundary,LinearEquiv.map_eq_zero_iff]
  constructor
  · rintro ⟨y,hy,h⟩
    rwa [← (S.changeCorrection T e).injective h]
  · exact fun h => ⟨x,h,rfl⟩

/-- The induced isomorphism on source discrepancy spaces. -/
def changeGap :
    ((Q →ₗ[K] N) ⧸ freedom S.boundary) ≃ₗ[K] ((Q' →ₗ[K] N') ⧸ freedom T.boundary) :=
  Submodule.Quotient.equiv _ _ (S.changeCorrection T e) (by
    rw [freedom,freedom,Submodule.map_sup,change_kernel,change_kernel])

/-- Push the specific obstruction class, without testing whether it vanishes. -/
theorem natural_location (h : S.Local) (k : T.Local) :
    S.changeGap T e (S.location h) = T.location k := by
  obtain ⟨x,hx⟩ := (S.feasible_iff S.lift_eq false).mpr (h false)
  obtain ⟨y,hy⟩ := (S.feasible_iff S.lift_eq true).mpr (h true)
  change S.boundary x false = _ at hx
  change S.boundary y true = _ at hy
  rw [S.location_eq h S.lift_eq hx hy,
    T.location_eq k (e.section_push S.lift_eq) (x := S.changeCorrection T e x)
      (y := S.changeCorrection T e y)
      (by rw [change_boundary,hx,change_error S T e S.lift_eq])
      (by rw [change_boundary,hy,change_error S T e S.lift_eq])]
  change (freedom T.boundary).mkQ (S.changeCorrection T e (x-y)) = _
  rw [map_sub]

end Incidence.Extension.Sequence
