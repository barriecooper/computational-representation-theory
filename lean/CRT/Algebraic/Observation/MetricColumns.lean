module

public import CRT.Algebraic.Observation.GramBlocks

/-!
# Orthogonal synthesis of simple columns
Evaluate on orthonormal bases to add squared gains without cross terms.
-/

@[expose] public section
noncomputable section
namespace Incidence.Spectrum
open Representation Module
open scoped InnerProductSpace
variable {G ι V W : Type} [Group G] [Fintype ι]
  {U : ι → Type} [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℂ (U i)]
  [∀ i, FiniteDimensional ℂ (U i)]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {σ : ∀ i, Representation ℂ G (U i)} [∀ i, IsIrreducible (σ i)]
  {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
  (b : ∀ i, OrthonormalBasis (Fin (finrank ℂ (U i))) ℂ (U i))
  (h : Separated σ) (a : ∀ i, MetricAction (σ i)) (p : MetricAction ρ)

/-- Evaluation using the metric on each simple. -/
def synth : Columns σ ρ →ₗ[ℂ] V where
  toFun x := ∑ i, ∑ j, x i j (b i j)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]

include h a p

private theorem pick (x : Columns σ ρ) (i : ι) (k : Fin (finrank ℂ (U i))) :
    ⟪x i k (b i k),synth b x⟫_ℂ = ⟪x i k (b i k),x i k (b i k)⟫_ℂ := by
  change ⟪_,∑ j, ∑ l, x j l (b j l)⟫_ℂ = _
  rw [inner_sum,Fintype.sum_eq_single i]
  · rw [inner_sum,Fintype.sum_eq_single k]
    intro l ne
    obtain ⟨c,e⟩ := scalarEnergy (a i) (x i k).toLinearMap (x i l).toLinearMap (by
      intro g u v
      change ⟪x i k _,x i l _⟫_ℂ = _
      rw [IntertwiningMap.isIntertwining (σ i) ρ,IntertwiningMap.isIntertwining (σ i) ρ,p g]
      rfl)
    exact (e _ _).trans (by rw [(b i).orthonormal.inner_eq_zero (Ne.symm ne),mul_zero])
  · intro j ne
    rw [inner_sum]
    apply Finset.sum_eq_zero
    intro l _
    let _ := h j i ne
    have z : (dagger (a i) p (x i k)).comp (x j l) = 0 := Subsingleton.elim _ _
    have t : (x i k).toLinearMap.adjoint (x j l (b j l)) = 0 := DFunLike.congr_fun z _
    exact (LinearMap.adjoint_inner_right (x i k).toLinearMap _ _).symm.trans
      (by rw [t,inner_zero_right])

/-- Pythagoras needs no exhaustion. -/
theorem synth_energy (x : Columns σ ρ) :
    ‖synth b x‖^2 = ∑ i, ∑ j, ‖x i j (b i j)‖^2 := by
  have e : ⟪synth b x,synth b x⟫_ℂ =
      ∑ i, ∑ j, ⟪x i j (b i j),x i j (b i j)⟫_ℂ := by
    change ⟪∑ i, ∑ j, x i j (b i j),synth b x⟫_ℂ = _
    simp_rw [sum_inner,pick b h a p]
  simpa only [map_sum, inner_self_eq_norm_sq_to_K,RCLike.re_ofReal_pow] using
    congrArg (RCLike.re (K := ℂ)) e

/-- Full dimension makes orthogonal synthesis onto. -/
theorem synth_onto (d : Full σ ρ) : Function.Surjective (synth (σ := σ) (ρ := ρ) b) := by
  suffices inj : Function.Injective (synth (σ := σ) (ρ := ρ) b) from
    (LinearEquiv.ofInjectiveOfFinrankEq _ inj ((size σ ρ).trans d)).surjective
  rw [injective_iff_map_eq_zero]
  intro x hx
  funext i j
  change x i j = 0
  by_contra ne
  have e := pick b h a p x i j
  rw [hx,inner_zero_right,eq_comm,inner_self_eq_zero] at e
  exact (b i).toBasis.ne_zero j
    ((IsIrreducible.injective_or_eq_zero (x i j)).resolve_right ne (e.trans (map_zero _).symm))
include b in

/-- Both ends of the squared gain interval transfer from the blocks. -/
theorem gain_interval (d : Full σ ρ) (q : MetricAction τ) (T : IntertwiningMap ρ τ)
    (lo hi : ℝ) (bounds : ∀ i (f : Copies σ ρ i) (u : U i),
      lo * ‖f u‖^2 ≤ ‖T (f u)‖^2 ∧ ‖T (f u)‖^2 ≤ hi * ‖f u‖^2) (v : V) :
    lo * ‖v‖^2 ≤ ‖T v‖^2 ∧ ‖T v‖^2 ≤ hi * ‖v‖^2 := by
  obtain ⟨x,rfl⟩ := synth_onto b h a p d v
  let y : Columns σ τ := fun i j => T.comp (x i j)
  have e : T (synth b x) = synth b y := by simp [synth,y,map_sum]
  rw [e,synth_energy b h a p,synth_energy b h a q]
  simp only [Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      (bounds i (x i j) (b i j)).1
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      (bounds i (x i j) (b i j)).2

omit a in
/-- Shift the Gram intertwiner before counting invisible copies. Every
eigenlevel (including zero) has the simple-dimension repetition factor. -/
theorem gram_multiplicity [Fintype G] (d : Full σ ρ) (q : MetricAction τ)
    (T : IntertwiningMap ρ τ) (c : ℂ) :
    finrank ℂ (Module.End.eigenspace (T.toLinearMap.adjoint.comp T.toLinearMap) c) =
      ∑ i, finrank ℂ (U i) *
        finrank ℂ (Module.End.eigenspace (block σ ρ ρ ((dagger p q T).comp T) i) c) := by
  let R := (dagger p q T).comp T
  let L := R - c • (1 : IntertwiningMap ρ ρ)
  have e (i) : (block σ ρ ρ L i).ker = Module.End.eigenspace (block σ ρ ρ R i) c := by
    ext f
    rw [LinearMap.mem_ker,Module.End.mem_eigenspace_iff]
    have eq : block σ ρ ρ L i f = block σ ρ ρ R i f - c • f := by ext; rfl
    rw [eq,sub_eq_zero]
  have k : L.toLinearMap.ker =
      Module.End.eigenspace (T.toLinearMap.adjoint.comp T.toLinearMap) c := by
    ext v
    rw [LinearMap.mem_ker,Module.End.mem_eigenspace_iff]
    change T.toLinearMap.adjoint (T.toLinearMap v) - c • v = 0 ↔ _
    rw [sub_eq_zero]
    rfl
  rw [← k,exact_nullity σ ρ ρ L h d]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun H : Submodule ℂ (Copies σ ρ i) => finrank ℂ (U i) * finrank ℂ H) (e i)

end Incidence.Spectrum
