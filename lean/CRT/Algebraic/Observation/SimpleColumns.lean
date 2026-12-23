module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.Analysis.Complex.Polynomial.Basic
/-!
# Independent simple contributions to an observation

Use `multiplicity` to read copy counts from characters. The evaluation
map `assemble` is injective even for an incomplete family by Schur and
Maschke. Completeness will only be needed for equality.
-/

@[expose] public section
noncomputable section
namespace Incidence.Spectrum
open Representation Module
open scoped BigOperators
variable {G ι V W : Type} [Group G] [Fintype G] [Fintype ι]
  {U : ι → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
  [∀ i, FiniteDimensional ℂ (U i)]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (σ : ∀ i, Representation ℂ G (U i)) [∀ i, IsIrreducible (σ i)]
  (ρ : Representation ℂ G V) (τ : Representation ℂ G W)

/-- Distinct indices name inequivalent types. -/
def Separated := ∀ i j, i ≠ j → IsEmpty (Representation.Equiv (σ i) (σ j))

/-- Intrinsic multiplicity spaces, with no choice of decomposition. -/
abbrev Copies (i : ι) := IntertwiningMap (σ i) ρ

omit [Fintype ι] [∀ i, IsIrreducible (σ i)] in
/-- Read a copy count by pairing with the inverse character. -/
theorem multiplicity (i : ι) :
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g * (σ i).character g⁻¹ =
      (finrank ℂ (Copies σ ρ i) : ℂ) := by
  let _ := invertibleOfNonzero (show (Nat.card G : ℂ) ≠ 0 by exact_mod_cast Nat.card_pos.ne')
  exact card_inv_mul_sum_char_mul_char_eq_finrank (σ i) ρ

/-- One intertwiner per basis direction in each requested simple. -/
abbrev Columns := ∀ i, Fin (finrank ℂ (U i)) → Copies σ ρ i

/-- Evaluate each intertwiner on the corresponding basis vector. -/
def assemble : Columns σ ρ →ₗ[ℂ] V where
  toFun x := ∑ i, ∑ j, x i j (finBasis ℂ (U i) j)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]

omit [FiniteDimensional ℂ V] in
private theorem retract {L : Type} [AddCommGroup L] [Module ℂ L]
    {π : Representation ℂ G L} [IsIrreducible π]
    (f : IntertwiningMap π ρ) (h : f ≠ 0) :
    ∃ p : IntertwiningMap ρ π, ∀ v, p (f v) = v := by
  have a := (IsIrreducible.injective_or_eq_zero f).resolve_right h
  let F := IntertwiningMap.equivLinearMapAsModule π ρ f
  obtain ⟨p,e⟩ := MonoidAlgebra.exists_leftInverse_of_injective F
    (LinearMap.ker_eq_bot.mpr a)
  exact ⟨(IntertwiningMap.equivLinearMapAsModule ρ π).symm p,
    fun v => LinearMap.congr_fun e v⟩

omit [Fintype G] [Fintype ι] [FiniteDimensional ℂ V] in
private theorem detect {i : ι} (f : Fin (finrank ℂ (U i)) → Copies σ ρ i)
    (p : IntertwiningMap ρ (σ i))
    (h : ∑ j, p (f j (finBasis ℂ (U i) j)) = 0) (k : Fin (finrank ℂ (U i))) :
    p (f k (finBasis ℂ (U i) k)) = 0 := by
  have g (j) : ∃ c : ℂ, ∀ v, p (f j v) = c • v := by
    obtain ⟨c,e⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2
      (p.comp (f j))
    exact ⟨c, fun v => DFunLike.congr_fun e.symm v⟩
  choose c hc using g
  simp_rw [hc] at h ⊢
  have u := (Fintype.linearIndependent_iff.mp (finBasis ℂ (U i)).linearIndependent) c h k
  rw [u,zero_smul]

omit [FiniteDimensional ℂ V] in
/-- No cancellation between the evaluated columns, including among
equivalent copies of one simple. The family need not be exhaustive. -/
theorem independent (h : Separated σ) : Function.Injective (assemble σ ρ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x e
  funext i k
  change x i k = 0
  by_contra a
  obtain ⟨p,u⟩ := retract ρ (x i k) a
  have y := congrArg p e
  change p (∑ j, ∑ l, x j l (finBasis ℂ (U j) l)) = p 0 at y
  rw [map_sum,map_zero,Fintype.sum_eq_single i] at y
  · rw [map_sum] at y
    have z := detect σ ρ (x i) p y k
    rw [u] at z
    exact (finBasis ℂ (U i)).ne_zero k z
  · intro j b
    let _ := h j i b
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro l _
    have v : p.comp (x j l) = 0 := Subsingleton.elim _ _
    exact DFunLike.congr_fun v _

omit [Fintype G] [∀ i, IsIrreducible (σ i)] in
/-- Dimension accounting for the chosen types. -/
theorem size : finrank ℂ (Columns σ ρ) =
    ∑ i, finrank ℂ (U i) * finrank ℂ (Copies σ ρ i) := by
  simp [Columns,finrank_pi_fintype]

end Incidence.Spectrum
