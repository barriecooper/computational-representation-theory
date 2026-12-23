module

public import CRT.Algebraic.Observation.SeedGain

/-!
# Rank of labelled observation batches

Each label buys its entire linear map. Kernels intersect even when labels
repeat a map. Use `insert_rank` for marginal information and `weighted`
for a smaller calculation from scalar orbit seeds.
-/

@[expose] public section
noncomputable section
namespace Incidence.Batches
open Module Spectrum Representation
variable {I V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] (F : I → V →ₗ[ℂ] W)

/-- Keep the labelled readings of the purchased subset. -/
def read (s : Finset I) : V →ₗ[ℂ] (↥s → W) := LinearMap.pi fun i => F i.val

/-- True image dimension, counting independent scalar constraints. -/
def rank (s : Finset I) := finrank ℂ (read F s).range

omit [FiniteDimensional ℂ V] in
/-- The unobserved directions are precisely the simultaneous zeros. -/
theorem silent (s : Finset I) (v : V) :
    v ∈ (read F s).ker ↔ ∀ i ∈ s, F i v = 0 := by
  rw [LinearMap.mem_ker,funext_iff]
  exact ⟨fun h i m => h ⟨i,m⟩,fun h i => h _ i.property⟩

omit [FiniteDimensional ℂ V] in
/-- Additional batches can only shrink the kernel. -/
theorem shrink {s t : Finset I} (h : s ⊆ t) : (read F t).ker ≤ (read F s).ker :=
  fun v m => (silent F s v).mpr fun i a => (silent F t v).mp m i (h a)

/-- Monotonicity holds independently of prices or feasibility. -/
theorem mono {s t : Finset I} (h : s ⊆ t) : rank F s ≤ rank F t := by
  unfold rank
  have a := (read F s).finrank_range_add_finrank_ker
  have b := (read F t).finrank_range_add_finrank_ker
  have c := Submodule.finrank_mono (shrink F h)
  omega

/-- No readings have rank zero. -/
theorem empty : rank F ∅ = 0 := by
  have e : (read F ∅).ker = ⊤ := by ext v; rw [silent]; simp
  have a := (read F ∅).finrank_range_add_finrank_ker
  rw [e,finrank_top] at a
  unfold rank
  omega

variable [DecidableEq I]

/-- Exact gain of purchasing a batch, including a redundant one. -/
theorem insert_rank (s : Finset I) (i : I) :
    rank F (insert i s) = rank F s +
      finrank ℂ ((F i).comp (read F s).ker.subtype).range := by
  have e : (read F (insert i s)).ker = ((read F s).prod (F i)).ker := by
    rw [LinearMap.ker_prod]
    ext v
    rw [Submodule.mem_inf,silent,silent,LinearMap.mem_ker]
    simp [and_comm]
  unfold rank
  rw [← marginal]
  have a := (read F (insert i s)).finrank_range_add_finrank_ker
  rw [e] at a
  exact Nat.add_right_cancel (a.trans ((read F s).prod (F i)).finrank_range_add_finrank_ker.symm)

/-- Diminishing returns for whole batches. -/
theorem diminishing {s t : Finset I} (h : s ⊆ t) (i : I) :
    rank F (insert i t) + rank F s ≤ rank F (insert i s) + rank F t := by
  have a : ((F i).comp (read F t).ker.subtype).range ≤
      ((F i).comp (read F s).ker.subtype).range := by
    rintro _ ⟨v,rfl⟩
    exact ⟨⟨v.val,shrink F h v.property⟩,rfl⟩
  rw [insert_rank,insert_rank]
  have := Submodule.finrank_mono a
  omega

/-- Submodularity in the union and intersection convention. -/
theorem submodular (s t : Finset I) :
    rank F (s ∪ t) + rank F (s ∩ t) ≤ rank F s + rank F t := by
  have e : (read F (s ∪ t)).ker = (read F s).ker ⊓ (read F t).ker := by
    ext v
    simp only [silent,Submodule.mem_inf,Finset.mem_union]
    grind
  have l : (read F s).ker ⊔ (read F t).ker ≤ (read F (s ∩ t)).ker :=
    sup_le (shrink F Finset.inter_subset_left) (shrink F Finset.inter_subset_right)
  have x := Submodule.finrank_mono l
  have y := Submodule.finrank_sup_add_finrank_inf_eq (read F s).ker (read F t).ker
  have a := (read F (s ∪ t)).finrank_range_add_finrank_ker
  rw [e] at a
  have b := (read F (s ∩ t)).finrank_range_add_finrank_ker
  have c := (read F s).finrank_range_add_finrank_ker
  have d := (read F t).finrank_range_add_finrank_ker
  unfold rank
  omega

section Orbits
variable {G ι : Type} [Group G] [Fintype G] [Fintype ι]
  {U : ι → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
  [∀ i, FiniteDimensional ℂ (U i)]
  (σ : ∀ i, Representation ℂ G (U i)) [∀ i, IsIrreducible (σ i)]
  (ρ : Representation ℂ G V) (L : I → Dual ℂ V)

/-- A single labelled orbit indexed by the whole group. -/
def orbitMap (i : I) : V →ₗ[ℂ] G → ℂ :=
  LinearMap.pi fun g => (L i).comp (ρ g⁻¹)

omit [DecidableEq I] in
/-- Replace the full observation matrix by weighted multiplicity ranks
when the simple types exhaust the source. -/
theorem weighted (h : Separated σ) (a : Full σ ρ) (s : Finset I) :
    rank (orbitMap ρ L) s = ∑ j, finrank ℂ (U j) *
      finrank ℂ (stack (σ j) ρ (fun i : s => L i.val)).range := by
  have b := (read (orbitMap ρ L) s).finrank_range_add_finrank_ker
  have e : read (orbitMap ρ L) s =
      (samples ρ (fun i : s => L i.val)).toLinearMap := rfl
  rw [e,sample_nullity ρ _ σ h a,← e,← a] at b
  unfold rank
  apply Nat.add_right_cancel (m := ∑ j, finrank ℂ (U j) *
    finrank ℂ (stack (σ j) ρ (fun i : s => L i.val)).ker)
  rw [b,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Nat.mul_add,LinearMap.finrank_range_add_finrank_ker]

end Orbits
end Incidence.Batches
