module

public import CRT.Algebraic.Observation.SimpleColumns

/-!
# Kernel bounds from selected character types

`bound` needs no completeness. `exact_nullity` computes the actual
loss from induced maps when the source dimension is exhausted. A
complete target decomposition is never required.
-/

@[expose] public section
noncomputable section
namespace Incidence.Spectrum
open Representation Module
variable {G ι V W : Type} [Group G] [Fintype G] [Fintype ι]
  {U : ι → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
  [∀ i, FiniteDimensional ℂ (U i)]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (σ : ∀ i, Representation ℂ G (U i)) [∀ i, IsIrreducible (σ i)]
  (ρ : Representation ℂ G V) (τ : Representation ℂ G W)

/-- Source completeness is a numerical condition on the character counts. -/
def Full := (∑ i, finrank ℂ (U i) * finrank ℂ (Copies σ ρ i)) = finrank ℂ V

/-- Equality of dimensions turns the independent evaluation into a chart. -/
def chart (h : Separated σ) (a : Full σ ρ) : Columns σ ρ ≃ₗ[ℂ] V :=
  LinearEquiv.ofInjectiveOfFinrankEq (assemble σ ρ) (independent σ ρ h)
    ((size σ ρ).trans a)

/-- Postcomposition is the intrinsic map on copies of type i. -/
def block (T : IntertwiningMap ρ τ) (i : ι) :
    Copies σ ρ i →ₗ[ℂ] Copies σ τ i := IntertwiningMap.llcomp (σ i) ρ τ T

/-- Apply a multiplicity-space map to each simple basis column. -/
def repeatMap (L : ∀ i, Copies σ ρ i →ₗ[ℂ] Copies σ τ i) :
    Columns σ ρ →ₗ[ℂ] Columns σ τ :=
  LinearMap.piMap fun i => LinearMap.piMap fun _ => L i

variable (T : IntertwiningMap ρ τ)

omit [Fintype G] [∀ i, IsIrreducible (σ i)] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] in
/-- The evaluation square intertwines the two observations. -/
theorem square (x : Columns σ ρ) :
    T (assemble σ ρ x) = assemble σ τ (repeatMap σ ρ τ (block σ ρ τ T) x) := by
  change T (∑ i, ∑ j, x i j (finBasis ℂ (U i) j)) = _
  simp only [map_sum]
  rfl

/-- One kernel vector per simple basis direction. -/
abbrev Lost := ∀ i, Fin (finrank ℂ (U i)) → (block σ ρ τ T i).ker

/-- Forget the kernel proofs columnwise. -/
def forget : Lost σ ρ τ T →ₗ[ℂ] Columns σ ρ :=
  LinearMap.piMap fun i => LinearMap.piMap fun _ => (block σ ρ τ T i).ker.subtype

/-- Realise each lost column family in the actual observation kernel. -/
def realize : Lost σ ρ τ T →ₗ[ℂ] T.toLinearMap.ker :=
  ((assemble σ ρ).comp (forget σ ρ τ T)).codRestrict _ fun x => by
    change T (assemble σ ρ _) = 0
    rw [square]
    have u : repeatMap σ ρ τ (block σ ρ τ T) (forget σ ρ τ T x) = 0 := by
      funext i j
      exact (x i j).property
    rw [u,map_zero]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- No multiplicity loss is counted twice. -/
theorem realize_injective (h : Separated σ) : Function.Injective (realize σ ρ τ T) := by
  intro x y e
  have u : forget σ ρ τ T x = forget σ ρ τ T y :=
    independent σ ρ h (congrArg Subtype.val e)
  funext i j
  exact Subtype.ext (congrFun (congrFun u i) j)

omit [FiniteDimensional ℂ W] in
/-- Under completeness every invisible vector is obtained this way. -/
theorem realize_surjective (h : Separated σ) (a : Full σ ρ) :
    Function.Surjective (realize σ ρ τ T) := by
  intro y
  obtain ⟨x,e⟩ := (chart σ ρ h a).surjective y.val
  change assemble σ ρ x = y.val at e
  have g : repeatMap σ ρ τ (block σ ρ τ T) x = 0 := by
    apply independent σ τ h
    rw [← square,e,map_zero]
    exact y.property
  exact ⟨fun i j => ⟨x i j,congrFun (congrFun g i) j⟩,Subtype.ext e⟩

omit [Fintype G] [∀ i, IsIrreducible (σ i)] [FiniteDimensional ℂ W] in
/-- Each block nullity is weighted by the simple dimension. -/
theorem lost_size : finrank ℂ (Lost σ ρ τ T) =
    ∑ i, finrank ℂ (U i) * finrank ℂ (block σ ρ τ T i).ker := by
  simp [Lost,finrank_pi_fintype]

omit [FiniteDimensional ℂ W] in
/-- Exact observation nullity via the induced multiplicity maps. -/
theorem exact_nullity (h : Separated σ) (a : Full σ ρ) :
    finrank ℂ T.toLinearMap.ker =
      ∑ i, finrank ℂ (U i) * finrank ℂ (block σ ρ τ T i).ker := by
  rw [← lost_size]
  exact (LinearEquiv.ofBijective _ ⟨realize_injective σ ρ τ T h,
    realize_surjective σ ρ τ T h a⟩).finrank_eq.symm

/-- The character deficit uses natural subtraction at each type. -/
def deficit := ∑ i, finrank ℂ (U i) * (finrank ℂ (Copies σ ρ i) - finrank ℂ (Copies σ τ i))

/-- Every equivariant observation loses at least the character deficit
on any pairwise inequivalent family, even a single missing type. -/
theorem bound (h : Separated σ) :
    deficit σ ρ τ ≤ finrank ℂ T.toLinearMap.ker := by
  apply le_trans _ (LinearMap.finrank_le_finrank_of_injective (realize_injective σ ρ τ T h))
  rw [lost_size]
  apply Finset.sum_le_sum
  intro i _
  apply Nat.mul_le_mul_left
  have e := (block σ ρ τ T i).finrank_range_add_finrank_ker
  have u := Submodule.finrank_le (block σ ρ τ T i).range
  omega

end Incidence.Spectrum
