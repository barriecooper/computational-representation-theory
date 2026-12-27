module

public import CRT.Algebraic.Deformation.Lifting.ZeroPath
public import CRT.Algebraic.Deformation.Lifting.TriangleChoice

/-!
# Fixed and adaptive design at the same product and slot budgets
Only the zero path must be a feasible separated list. Use market for the
reduction to a scalar test and buy for the clipped positive-data optimum.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open Matrix Polynomial
open scoped ComplexConjugate
variable {n : ℕ} {z : Fin n → ℂ} {H L δ : ℝ} {E : (Fin n → ℂ) → Prop}
open ProductWitnessTangent ProjectiveProductPrograms
variable {r : ℝ} {M : ℕ}

/-- On a regular circle the inverse times the nuisance block has one alias
per column. For the compiler grid the common power is r to the n by wraps. -/
theorem regularAlias (hn : 2 ≤ n) (inj : Function.Injective z) (h : Regular z)
    (j k : Fin n) (l : Fin (n-1)) :
    ((nodeMatrix z)⁻¹ * high z) k l =
      z j^n * (if k.val = l.val then 1 else 0) := by
  let i : Fin n := ⟨l.val,by omega⟩
  rw [Matrix.mul_apply]
  have w := reproduce hn inj k i
  have eq : (if k.val = l.val then (1:ℂ) else 0) = if k = i then 1 else 0 := by
    by_cases h : k = i
    · simp [h,i]
    simp [h,show k.val ≠ l.val from fun e => h (Fin.ext e)]
  rw [eq]
  rw [← w,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  change _ * z t^(n+l.val) = z j^n * (_ * z t^l.val)
  rw [pow_add,h t j]
  ring

/-- The actual grid program has the same inverse weights as arbitrary-node inversion. -/
theorem gridPlaced (hr : 0 < r) (M : ℕ) :
    placed (n := n) (grid r) M = scheme n M r := by
  let D := evaluationDecomposition n n r
  let A : Matrix (Fin n) (Fin n) ℂ := D.weight
  let V := nodeMatrix (n := n) (grid r)
  have u : A * V = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    simpa only [eq_comm,A,D,V,nodeMatrix] using character hr i j
  have w : V⁻¹ = A := Matrix.inv_eq_left_inv u
  have a : V = D.left := by
    ext i j
    simp [V,nodeMatrix,D,evaluationDecomposition,grid,mul_pow,pow_mul]
  unfold placed scheme
  change scaledDecomposition ⟨V,V,fun k j => V⁻¹ k j⟩ _ = _
  rw [w,a]
  rfl

/-- A single admissible list at fixed product count. No restriction on other paths. -/
def Listed (M : ℕ) (z : Fin n → ℂ) :=
  ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ (∀ j, ‖z j‖ = r) ∧ slotHeight (placed z M).program ≤ M

/-- Any feasible deterministic policy can be replaced by the ordinary fixed grid.
The converse uses a constant policy. Both claims use the original noise model. -/
theorem market (hn : 2 ≤ n) (hm : 1 ≤ M) (hp : 0 ≤ H) (hd : 0 ≤ δ)
    (noise : Noise E δ) :
    (∃ P F, Listed M (zeroPath P) ∧ adaptiveRisk P H E F L) ↔
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ slotHeight (scheme n M r).program ≤ M ∧
        Possible (grid r) H E L := by
  constructor
  · rintro ⟨P,F,⟨r,hr,hu,c,s⟩,t⟩
    have f := freeze hn hp (E := Box δ) (P := P) (F := F) (L := L)
      (fun _ => by simpa using hd) (fun e a i => by simpa using a i)
      (fun p a e b => t p a e (noise.inside e b))
    have i := distinct hn hp (fun _ => by simpa using hd) f
    exact ⟨r,hr,hu,(slots hn hm hr hu).mpr (nodeFloor hn hm i hr hu c s),
      (minimax hn hr hu hd hp noise).mpr (circleBound hn hr hu hp hd c (box_noise n δ) f)⟩
  rintro ⟨r,hr,hu,s,F,t⟩
  refine ⟨fun j _ => grid r j,F,⟨r,hr,hu,radius hr,?_⟩,?_⟩
  · change slotHeight (placed (grid r : Fin n → ℂ) M).program ≤ M
    rwa [gridPlaced hr M]
  intro p a e b k
  have w : transcript (fun j _ => grid r j) (fun j x => p.eval x + e j) =
      fun j : Fin n => p.eval (grid r j) + e j := by
    funext j
    rw [transcript]
  rw [w]
  exact t p a e b k

/-- The same clipped optimum decides deterministic adaptive purchases for every n. -/
theorem buy (hn : 2 ≤ n) (hm : 1 ≤ M) (hp : 0 < H) (hd : 0 < δ) (noise : Noise E δ) :
    ∃ a b c : ℝ, 0 ≤ a ∧ turn n H δ a = 0 ∧ b ∈ Set.Ioo (0:ℝ) 1 ∧
      balance n H δ b = 0 ∧ 0 < c ∧ n*(M:ℝ)^3*c^(n-1) = 1 ∧
      ∀ L : ℝ, (∃ P F, Listed M (zeroPath P) ∧ adaptiveRisk P H E F L) ↔
        envelope n H δ (choice a b c) ≤ L := by
  obtain ⟨a,b,c,u,v,w,x,y,t,_,_,_,d⟩ := design hn hm hp hd noise
  exact ⟨a,b,c,u,v,w,x,y,t,fun L => (market hn hm hp.le hd.le noise).trans (d L)⟩

end Incidence.BilinearTensor.Noisy
