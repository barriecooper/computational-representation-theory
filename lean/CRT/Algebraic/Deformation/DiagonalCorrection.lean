module

public import CRT.Algebraic.Deformation.Correction

/-!
# Diagonal common corrections

Only equal outputs matter in a simultaneous lift problem. Use
`sourceEquiv` then `valueEquiv` to embed its gap in the discrepancy space.
-/

@[expose] public section
noncomputable section
namespace Incidence.Correction
open LinearMap Submodule
variable {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] (A C : X →ₗ[K] Y)

/-- The ordered pair of equations. -/
def arms : X →ₗ[K] Bool → Y := LinearMap.pi fun i => if i then C else A

/-- Repeat a common value in the two restricted ranges. -/
def diagonalData : ↥(A.range ⊓ C.range) →ₗ[K] Feasible (arms A C) where
  toFun w i := ⟨w.val, by cases i; exact w.property.1; exact w.property.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Discrepancy of diagonal data in the full source quotient. -/
def diagonal : ↥(A.range ⊓ C.range) →ₗ[K] X ⧸ (A.ker ⊔ C.ker) :=
  (difference (arms A C)).toLinearMap.comp
    ((joint (arms A C)).range.mkQ.comp (diagonalData A C))

/-- Evaluate using any two preimages. -/
theorem diagonal_apply (w : ↥(A.range ⊓ C.range)) {x y : X}
    (hx : A x = w.val) (hy : C y = w.val) :
    diagonal A C w = (A.ker ⊔ C.ker).mkQ (x-y) :=
  difference_apply (arms A C) (diagonalData A C w) (x := x) (y := y) hx hy

/-- Precisely the values lifted by one input disappear. -/
theorem diagonal_kernel : (diagonal A C).ker =
    ((A-C).ker.map A).comap (A.range ⊓ C.range).subtype := by
  ext w
  rw [LinearMap.mem_ker]
  change difference (arms A C) ((joint (arms A C)).range.mkQ (diagonalData A C w)) = 0 ↔
    w.val ∈ (A-C).ker.map A
  rw [LinearEquiv.map_eq_zero_iff, solve]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x, LinearMap.mem_ker.mpr (sub_eq_zero.mpr
      ((show A x = w.val from h false).trans (show C x = w.val from h true).symm)), h false⟩
  · rintro ⟨x,h,e⟩
    change x ∈ (A-C).ker at h
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h
    exact ⟨x,by intro i; cases i; exact e; exact h.symm.trans e⟩

/-- Common values modulo simultaneous values give exactly the diagonal image. -/
def valueEquiv :
    (↥(A.range ⊓ C.range) ⧸ ((A-C).ker.map A).comap (A.range ⊓ C.range).subtype)
      ≃ₗ[K] (diagonal A C).range :=
  (quotEquivOfEq _ _ (diagonal_kernel A C).symm).trans (diagonal A C).quotKerEquivRange

/-- Send an eligible source class to its common output class. -/
def sourceEquiv :
    (↥(C.range.comap A) ⧸ (A.ker ⊔ (A-C).ker).comap (C.range.comap A).subtype)
      ≃ₗ[K] (↥(A.range ⊓ C.range) ⧸ ((A-C).ker.map A).comap (A.range ⊓ C.range).subtype) := by
  let r : ↥(C.range.comap A) →ₗ[K] ↥(A.range ⊓ C.range) :=
    (A.domRestrict _).codRestrict _ fun x => ⟨⟨x,rfl⟩,x.property⟩
  let N := ((A-C).ker.map A).comap (A.range ⊓ C.range).subtype
  let f := N.mkQ.comp r
  have h : (A.ker ⊔ (A-C).ker).comap (C.range.comap A).subtype = f.ker := by
    ext t
    rw [show A.ker ⊔ (A-C).ker = ((A-C).ker.map A).comap A by
      rw [comap_map_eq, sup_comm], LinearMap.mem_ker]
    exact (Quotient.mk_eq_zero (x := r t) N).symm
  refine (quotEquivOfEq _ _ h).trans (LinearMap.quotKerEquivOfSurjective f ?_)
  intro z
  obtain ⟨⟨y,hy⟩,rfl⟩ := N.mkQ_surjective z
  obtain ⟨x,rfl⟩ := hy.1
  exact ⟨⟨x,hy.2⟩,rfl⟩

/-- The composite on representatives retains the ordered sign. -/
theorem source_apply (x : C.range.comap A) (y : X) (h : C y = A x) :
    (valueEquiv A C (sourceEquiv A C (Submodule.Quotient.mk x))).val =
      (A.ker ⊔ C.ker).mkQ (x.val-y) :=
  diagonal_apply A C ⟨A x,⟨x,rfl⟩,x.property⟩ (x := x.val) (y := y) rfl h

end Incidence.Correction
