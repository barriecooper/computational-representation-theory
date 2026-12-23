module

public import CRT.Algebraic.Observation.CharacterBound

/-!
# Complete scalar orbits from seed restrictions

Use left translation on the group index. A copy is invisible exactly
when every seed kills it at the identity. This replaces a group-sized
matrix by one covector per seed and simple type.
-/

@[expose] public section
noncomputable section
namespace Incidence.Spectrum
open Representation Module
variable {G I V S : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup S] [Module ℂ S] (π : Representation ℂ G S)
  (ρ : Representation ℂ G V) (L : I → Dual ℂ V)

/-- Left translation preserves the label of the probe. -/
def translates (G I : Type) [Group G] : Representation ℂ G (I → G → ℂ) where
  toFun g :=
    { toFun := fun x i j => x i (g⁻¹*j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext; intro x; funext i j
    change x i ((1 : G)⁻¹*j) = x i j
    simp
  map_mul' g h := by
    apply LinearMap.ext; intro x; funext i j
    change x i ((g*h)⁻¹*j) = x i (h⁻¹*(g⁻¹*j))
    simp [mul_assoc]

/-- Actual samples, with repetitions retained. -/
def samples : IntertwiningMap ρ (translates G I) where
  toLinearMap := LinearMap.pi fun i => LinearMap.pi fun g => (L i).comp (ρ g⁻¹)
  isIntertwining' g := by
    apply LinearMap.ext; intro v; funext i j
    change L i (ρ j⁻¹ (ρ g v)) = L i (ρ (g⁻¹*j)⁻¹ v)
    simp

/-- Individual sample before using equivariance. -/
theorem samples_apply (v : V) (i : I) (g : G) :
    (samples ρ L).toLinearMap v i g = L i (ρ g⁻¹ v) := rfl

/-- Restrict each scalar seed to each candidate embedding. -/
def stack : IntertwiningMap π ρ →ₗ[ℂ] I → Dual ℂ S where
  toFun f i := (L i).comp f.toLinearMap
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Any symmetry of the functional forces fixed covectors on its copies. -/
theorem stack_fixed (f : IntertwiningMap π ρ) (i : I) (g : G)
    (fix : ∀ v, L i (ρ g v) = L i v) (s : S) :
    stack π ρ L f i (π g s) = stack π ρ L f i s := by
  change L i (f (π g s)) = L i (f s)
  rw [f.isIntertwining,fix]

/-- Evaluation at the identity detects zero of an entire orbit block. -/
theorem invisible (f : IntertwiningMap π ρ) :
    (∀ s, samples ρ L (f s) = 0) ↔ stack π ρ L f = 0 := by
  constructor
  · intro h
    funext i; apply LinearMap.ext; intro s
    have e : L i (ρ (1 : G)⁻¹ (f s)) = 0 := congrFun (congrFun (h s) i) 1
    change L i (f s) = 0
    simpa using e
  intro h s
  funext i g
  change L i (ρ g⁻¹ (f s)) = 0
  rw [← f.isIntertwining]
  exact LinearMap.congr_fun (congrFun h i) _

variable {ι : Type} [Fintype G] [Fintype ι] [FiniteDimensional ℂ V]
  {U : ι → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
  [∀ i, FiniteDimensional ℂ (U i)]
  (σ : ∀ i, Representation ℂ G (U i)) [∀ i, IsIrreducible (σ i)]

/-- Exact orbit nullity from small seed stacks when the selected
types exhaust the source. No target character decomposition is needed. -/
theorem sample_nullity (h : Separated σ) (a : Full σ ρ) :
    finrank ℂ (samples ρ L).toLinearMap.ker =
      ∑ i, finrank ℂ (U i) * finrank ℂ (stack (σ i) ρ L).ker := by
  rw [exact_nullity σ ρ _ _ h a]
  apply Finset.sum_congr rfl
  intro i _
  have e : (block σ ρ _ (samples ρ L) i).ker = (stack (σ i) ρ L).ker := by
    ext f
    rw [LinearMap.mem_ker,LinearMap.mem_ker,← invisible]
    constructor
    · intro z s
      exact congrArg (fun k : IntertwiningMap (σ i) (translates G I) => k s) z
    intro z
    ext s j g
    exact congrFun (congrFun (z s) j) g
  rw [e]

end Incidence.Spectrum
