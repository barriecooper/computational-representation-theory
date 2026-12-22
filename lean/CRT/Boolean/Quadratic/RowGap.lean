module

public import CRT.Boolean.Quadratic.QuadraticTests

/-!
# The gap between whole and separate quadratic tests

Use `whole_apply` with the internal and mixed maps to recover the whole
test on target parts. `gapEquiv` measures the loss relative to separate
testing. `line_source` and `line_target` give binary agreement boundaries.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.RowGap

open Module Submodule QuadraticTests
variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
variable (A C : V →ₗ[F] W)

/-- Target parts invisible after discarding all mixed values. -/
def whole := C.range.comap A

/-- Target parts left by taking the span of the two solution kernels. -/
def separate := A.ker ⊔ (A+C).ker

/-- This is the exact inverse image of the translated kernel's image. -/
theorem separate_eq : separate A C = ((A+C).ker.map A).comap A := by
  rw [comap_map_eq, sup_comm]
  rfl

private theorem match_values (x : V) : x ∈ (A+C).ker ↔ A x = C x := by
  rw [LinearMap.mem_ker, LinearMap.add_apply]
  exact (show ∀ i j : W, i+j = 0 ↔ i = j from fun i j => by
    constructor
    · intro h
      exact add_right_cancel (h.trans (twice j).symm)
    · rintro rfl
      exact twice _) _ _

/-- A translated solution matches the same input under both maps. -/
theorem image_le : (A+C).ker.map A ≤ A.range ⊓ C.range := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨⟨x,rfl⟩,⟨x,((match_values A C x).mp hx).symm⟩⟩

/-- Separate testing is at least as discriminating as the whole test. -/
theorem inclusion : separate A C ≤ whole A C := by
  rw [separate_eq]
  exact comap_mono ((image_le A C).trans inf_le_right)

/-- Equality requires simultaneous lifts for all common image values. -/
theorem agree : separate A C = whole A C ↔
    (A+C).ker.map A = A.range ⊓ C.range := by
  constructor
  · intro h
    have e := congrArg (Submodule.map A) h
    rw [separate_eq, whole, map_comap_eq, map_comap_eq,
      inf_eq_right.mpr ((image_le A C).trans inf_le_left)] at e
    exact e
  · intro h
    rw [separate_eq, h, comap_inf, show A.range.comap A = ⊤ from top_unique fun t _ => ⟨t,rfl⟩, top_inf_eq]
    rfl

/-- Both tests have a sharp decision gap exactly when all internal
values have mixed lifts but some have no simultaneous lift. -/
theorem silent_iff : whole A C = ⊤ ∧ separate A C ≠ ⊤ ↔
    A.range ≤ C.range ∧ (A+C).ker.map A ≠ A.range := by
  have h : whole A C = ⊤ ↔ A.range ≤ C.range := by
    rw [whole, eq_top_iff, ← map_le_iff_le_comap, Submodule.map_top]
  rw [h]
  refine and_congr_right fun e => ?_
  rw [← h.mpr e, ne_eq, agree, inf_eq_left.mpr e]

/-- Restriction to the two spaces before passing to the gap quotients. -/
def restrict : whole A C →ₗ[F] ↥(A.range ⊓ C.range) :=
  (A.domRestrict (whole A C)).codRestrict _ fun x => ⟨⟨x,rfl⟩,x.property⟩

/-- The induced map sends the class of t to the class of A t. Both
quotient denominators are pulled back along their ambient inclusions. -/
noncomputable def gapEquiv :
    (whole A C ⧸ (separate A C).comap (whole A C).subtype) ≃ₗ[F]
    (↥(A.range ⊓ C.range) ⧸ ((A+C).ker.map A).comap (A.range ⊓ C.range).subtype) := by
  let N := ((A+C).ker.map A).comap (A.range ⊓ C.range).subtype
  let f := N.mkQ.comp (restrict A C)
  have h : (separate A C).comap (whole A C).subtype = f.ker := by
    ext t
    rw [separate_eq, LinearMap.mem_ker]
    exact (Quotient.mk_eq_zero (x := restrict A C t) N).symm
  refine (quotEquivOfEq _ _ h).trans (LinearMap.quotKerEquivOfSurjective f ?_)
  intro z
  obtain ⟨⟨y,hy⟩,rfl⟩ := N.mkQ_surjective z
  obtain ⟨x,rfl⟩ := hy.1
  exact ⟨⟨x,hy.2⟩,rfl⟩

/-- Finite-dimensional gap, in additive form to avoid truncated subtraction. -/
theorem dimension [FiniteDimensional F V] [FiniteDimensional F W] :
    finrank F (whole A C) + finrank F ((A+C).ker.map A) =
      finrank F (separate A C) + finrank F ↥(A.range ⊓ C.range) := by
  have aux (P S : Submodule F V) (e : S ≤ P) :
      finrank F (S.comap P.subtype) = finrank F S := by
    rw [((S.comap P.subtype).equivMapOfInjective _ P.subtype_injective).finrank_eq,
      map_comap_subtype, inf_eq_right.mpr e]
  have aux' (P S : Submodule F W) (e : S ≤ P) :
      finrank F (S.comap P.subtype) = finrank F S := by
    rw [((S.comap P.subtype).equivMapOfInjective _ P.subtype_injective).finrank_eq,
      map_comap_subtype, inf_eq_right.mpr e]
  have h := ((separate A C).comap (whole A C).subtype).finrank_quotient_add_finrank
  have j := (((A+C).ker.map A).comap (A.range ⊓ C.range).subtype).finrank_quotient_add_finrank
  rw [aux _ _ (inclusion A C), (gapEquiv A C).finrank_eq] at h
  rw [aux' _ _ (image_le A C)] at j
  omega

private theorem uniq [FiniteDimensional F V] (h : finrank F V ≤ 1)
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) : x = y := by
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp h
  obtain ⟨i,rfl⟩ := hv x
  obtain ⟨j,rfl⟩ := hv y
  have bin (k : F) : k = 0 ∨ k = 1 := by decide +revert
  rcases bin i with rfl|rfl <;> rcases bin j with rfl|rfl <;> simp_all

/-- A binary target of dimension at most one has only one possible
nonzero lift. Thus the two tests always agree there. -/
theorem line_source [FiniteDimensional F V] (h : finrank F V ≤ 1) :
    separate A C = whole A C := by
  apply (agree A C).mpr
  apply le_antisymm (image_le A C)
  rintro w ⟨⟨x,rfl⟩,⟨y,e⟩⟩
  by_cases hx : A x = 0
  · rw [hx]
    exact zero_mem _
  have eq := uniq h (x := x) (y := y) (by intro j; simp [j] at hx)
    (by intro j; simp [j] at e; exact hx e.symm)
  exact ⟨x,(match_values _ _ _).mpr (by rw [← e,eq]),rfl⟩

/-- For one binary equation coordinate, distinct lifts either work
individually or their sum works. This also covers a zero quotient. -/
theorem line_target [FiniteDimensional F W] (h : finrank F W ≤ 1) :
    separate A C = whole A C := by
  apply (agree A C).mpr
  apply le_antisymm (image_le A C)
  rintro w ⟨⟨x,rfl⟩,⟨y,e⟩⟩
  by_cases hx : A x = 0
  · rw [hx]
    exact zero_mem _
  by_cases hc : C x = 0
  · by_cases ha : A y = 0
    · exact ⟨x+y,(match_values _ _ _).mpr (by simp [ha,hc,e]),by simp [ha]⟩
    · exact ⟨y,(match_values _ _ _).mpr (e.symm ▸ uniq h ha hx),uniq h ha hx⟩
  · exact ⟨x,(match_values _ _ _).mpr (uniq h hx hc),rfl⟩

variable (Q : QuadraticMap F V W) (T : Submodule F V)

/-- The mixed polar map reduced modulo the target cross terms. -/
def mixed (s : V) : T →ₗ[F] W ⧸ cross Q T :=
  (cross Q T).mkQ.comp ((Q.polarBilin s).domRestrict T)

/-- The whole kernel really is the restriction of the test on the
extension. If Q s vanishes, that test also vanishes on the extra line. -/
theorem whole_apply (s : V) (t : T) :
    t ∈ whole (delta Q T) (mixed Q T s) ↔
    delta Q (T ⊔ span F {s}) ⟨t,mem_sup_left t.property⟩ = 0 := by
  have e : (mixed Q T s).range = (T.map (Q.polarBilin s)).map (cross Q T).mkQ := by
    rw [mixed, LinearMap.range_comp, LinearMap.range_domRestrict]
  change (cross Q T).mkQ (Q t) ∈ (mixed Q T s).range ↔
    (cross Q (T ⊔ span F {s})).mkQ (Q t) = 0
  rw [e, (cross Q (T ⊔ span F {s})).mkQ_apply, Quotient.mk_eq_zero, extension_cross]
  rw [← Submodule.mem_comap]
  rw [comap_map_eq, ker_mkQ, sup_comm]

/-- Moving the origin within its coset changes the polar map only by
discarded cross terms. Both kernel constructions are therefore invariant. -/
theorem representative (s : V) {u : V} (hu : u ∈ T) :
    mixed Q T (s+u) = mixed Q T s := by
  ext t
  change (cross Q T).mkQ (Q.polarBilin (s+u) t) = (cross Q T).mkQ (Q.polarBilin s t)
  rw [map_add, LinearMap.add_apply, map_add,
    show (cross Q T).mkQ (Q.polarBilin u t) = 0 from
      (Quotient.mk_eq_zero _).mpr (cross_mem Q T hu t.property), add_zero]

end Incidence.BooleanQuadratic.RowGap
