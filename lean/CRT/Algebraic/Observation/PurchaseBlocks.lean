module

public import CRT.Algebraic.Observation.RobustMarket

/-!
# A lower frame inequality on multiplicity spaces
Each complete equivariant offer contributes one quadratic form per
simple. A partial list still detects failure without a dimension count.
-/

@[expose] public section
noncomputable section
namespace Incidence.Spectrum
open Representation Module Recovery
open scoped InnerProductSpace
variable {G ι V I : Type} [Group G] [Fintype ι]
  {U : ι → Type} [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℂ (U i)]
  [∀ i, FiniteDimensional ℂ (U i)]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {W : I → Type} [∀ j, NormedAddCommGroup (W j)] [∀ j, InnerProductSpace ℂ (W j)]
  [∀ j, FiniteDimensional ℂ (W j)]
  {σ : ∀ i, Representation ℂ G (U i)} [∀ i, IsIrreducible (σ i)]
  {ρ : Representation ℂ G V} {τ : ∀ j, Representation ℂ G (W j)}
  (T : ∀ j, IntertwiningMap ρ (τ j)) (s : Finset I) (c : ℝ)

/-- Test each copy combination in a single simple type. -/
def BlockFloor (σ : ∀ i, Representation ℂ G (U i)) :=
  ∀ i (f : Copies σ ρ i) (u : U i), c * ‖f u‖^2 ≤ ∑ j ∈ s, ‖T j (f u)‖^2

omit [Fintype ι] [∀ i, FiniteDimensional ℂ (U i)] [FiniteDimensional ℂ V]
  [∀ j, FiniteDimensional ℂ (W j)] [∀ i, IsIrreducible (σ i)] in
/-- A failed block test excludes a purchase with no exhaustion hypothesis. -/
theorem necessaryBlock (h : Floor (Recovery.stack (fun j => (T j).toLinearMap) s) c) :
    BlockFloor T s c σ := by
  intro i f u
  have a := h (f u)
  rw [Recovery.energy] at a
  exact a

variable (b : ∀ i, OrthonormalBasis (Fin (finrank ℂ (U i))) ℂ (U i))
  (h : Separated σ) (a : ∀ i, MetricAction (σ i)) (p : MetricAction ρ)
  (q : ∀ j, MetricAction (τ j))

include b h a p q in
/-- Exhaustion promotes the additive block inequalities to a global iff. -/
theorem blockDecision (d : Full σ ρ) :
    Floor (Recovery.stack (fun j => (T j).toLinearMap) s) c ↔ BlockFloor T s c σ := by
  refine ⟨necessaryBlock T s c,?_⟩
  intro r v
  obtain ⟨x,rfl⟩ := synth_onto b h a p d v
  rw [Recovery.energy,synth_energy b h a p]
  have eq (j : I) : ‖(T j).toLinearMap (synth b x)‖^2 =
      ∑ i, ∑ k, ‖T j (x i k (b i k))‖^2 := by
    let y : Columns σ (τ j) := fun i k => (T j).comp (x i k)
    have e : (T j).toLinearMap (synth b x) = synth b y := by simp [synth,y,map_sum]
    rw [e,synth_energy b h a (q j)]
    rfl
  simp_rw [eq]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun k _ => r i (x i k) (b i k)

end Incidence.Spectrum
