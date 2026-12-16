module

public import CRT.Algebraic.Deformation.InterfaceMaps

/-! # A filtration of the obstruction space by successive interface tests -/

@[expose] public section
noncomputable section
namespace Incidence.Gluing
open LinearMap
variable {R X Y H W : Type} [CommRing R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup H] [Module R H]
  [AddCommGroup W] [Module R W]
  (A : X →ₗ[R] Y) (D : X →ₗ[R] H) (F : X →ₗ[R] W)

abbrev Defect := range D ⧸ range (adjust A D)

theorem represented (q : Defect A D) : ∃ x, obstruction A D x = q := by
  induction q using Submodule.Quotient.induction_on with
  | _ u =>
    obtain ⟨x,h⟩ := u.property
    have e : D.rangeRestrict x = u := Subtype.ext h
    exact ⟨x,congrArg (range (adjust A D)).mkQ e⟩

/-- Forget the second test. This map need not have a preferred section. -/
def first : Comparison A (D.prod F) A D where
  state := LinearMap.id
  signal := LinearMap.fst _ _ _
  output := LinearMap.id
  local_eq _ := rfl
  match_eq _ := rfl

/-- Only the still available homogeneous adjustments act at the next stage. -/
def later : Comparison (joint A D) (F.comp (ker D).subtype) A (D.prod F) where
  state := (ker D).subtype
  signal := LinearMap.inr _ _ _
  output := LinearMap.id
  local_eq _ := rfl
  match_eq x := Prod.ext (mem_ker.mp x.property) rfl

theorem first_surjective : Function.Surjective (first A D F).transport := by
  intro q
  obtain ⟨x,rfl⟩ := represented A D q
  exact ⟨_,(first A D F).natural x⟩

theorem later_injective : Function.Injective (later A D F).transport := by
  apply (injective_iff_map_eq_zero _).mpr
  intro q h
  obtain ⟨x,rfl⟩ := represented _ _ q
  rw [Comparison.natural,vanish] at h
  obtain ⟨z,e,m⟩ := h
  rw [vanish]
  exact ⟨⟨z,mem_ker.mpr (congrArg Prod.fst m)⟩,e,congrArg Prod.snd m⟩

theorem successive : ker (first A D F).transport = range (later A D F).transport := by
  ext q
  constructor
  · obtain ⟨x,rfl⟩ := represented _ _ q
    rw [mem_ker,Comparison.natural,vanish]
    rintro ⟨z,e,h⟩
    refine ⟨obstruction _ _ ⟨z,h⟩,?_⟩
    rw [Comparison.natural]
    exact independent _ _ e
  · rintro ⟨q,rfl⟩
    obtain ⟨x,rfl⟩ := represented _ _ q
    rw [mem_ker,Comparison.natural,Comparison.natural,vanish]
    exact ⟨x.val,rfl,x.property⟩

/-- The defect comparison between stages is canonical even over rings. -/
def successiveEquiv :
    Defect (joint A D) (F.comp (ker D).subtype) ≃ₗ[R] ker (first A D F).transport :=
  (LinearEquiv.ofInjective _ (later_injective A D F)).trans
    (LinearEquiv.ofEq _ _ (successive A D F).symm)

/-- A joint obstruction invisible to both separate tests is exactly a
second-stage class that disappears upon allowing all original corrections. -/
def relax : Comparison (joint A D) (F.comp (ker D).subtype) A F where
  state := (ker D).subtype
  signal := LinearMap.id
  output := LinearMap.id
  local_eq _ := rfl
  match_eq _ := rfl

theorem hidden :
    (∀ x, obstruction A D x = 0 → obstruction A F x = 0 →
      obstruction A (D.prod F) x = 0) ↔ Function.Injective (relax A D F).transport := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h q e
    obtain ⟨x,rfl⟩ := represented _ _ q
    rw [Comparison.natural] at e
    apply later_injective A D F
    rw [Comparison.natural,map_zero]
    exact h x.val ((vanish _ _ _).mpr ⟨x.val,rfl,x.property⟩) e
  intro h x a b
  obtain ⟨z,e,m⟩ := (vanish _ _ _).mp a
  have t : obstruction (joint A D) (F.comp (ker D).subtype) ⟨z,m⟩ = 0 := by
    apply h
    rw [Comparison.natural]
    exact (independent A F e).trans b
  rw [← independent A (D.prod F) e]
  exact ((later A D F).natural ⟨z,m⟩).symm.trans (by rw [t,map_zero])

end Incidence.Gluing
