module

public import CRT.Algebraic.Observation.PairedObstruction
public import CRT.Algebraic.Observation.Saturated

/-!
# A marked monitor with two complementary outputs

The two port coordinates are physical. A signed rotation distinguishes
sum from difference, even though the ordinary polar transpose treats
both ports symmetrically. The unrestricted plane calculation uses only
the metric. The graph obstruction uses ordinary transpose symmetry.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Monitor
open Matrix
variable {n k : ℕ} {J A : Sq n} {a b : ℝ}

/-- A quarter turn in orthogonal wire pairs. Transpose skewness refers
to the bilinear pairing, isometry to the Hermitian metric. -/
structure Rotation (J : Sq n) : Prop where
  /-- Reversing a pair changes the sign. -/
  skew : J.transpose = -J
  /-- Two turns give a sign reversal. -/
  twice : ∀ x, J *ᵥ J *ᵥ x = -x
  /-- The Euclidean energy is unchanged. -/
  iso : ∀ x, energy (J *ᵥ x) = energy x

/-- Exchange two groups of k coordinates and negate the second group. -/
def quarter (k : ℕ) : Sq (k+k) :=
  reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks (0 : Sq k) (1 : Sq k) (-1 : Sq k) (0 : Sq k))

/-- The signed harness evaluated on a specified coordinate. -/
theorem quarter_apply (x : Fin (k+k) → ℂ) (i : Fin k ⊕ Fin k) :
    (quarter k *ᵥ x) (finSumFinEquiv i) =
      Sum.elim (fun j => x (finSumFinEquiv (Sum.inr j)))
        (fun j => -x (finSumFinEquiv (Sum.inl j))) i := by
  let e : Fin k ⊕ Fin k ≃ Fin (k+k) := finSumFinEquiv
  let M := fromBlocks (0 : Sq k) (1 : Sq k) (-1 : Sq k) (0 : Sq k)
  have h : (quarter k *ᵥ x) (e i) = (M *ᵥ (x ∘ e)) i := by
    unfold mulVec dotProduct
    rw [← Equiv.sum_comp e (fun j => quarter k (e i) j * x j)]
    apply Finset.sum_congr rfl
    intro j _
    simp [quarter,e,M]
  rw [h]
  cases i <;> simp [M,fromBlocks_mulVec,e,Function.comp,Matrix.neg_mulVec]

/-- The marked rotation exists at every positive even size and also
in dimension zero. It needs only permutation and sign changes. -/
theorem quarterRotation (k : ℕ) : Rotation (quarter k) := by
  let e : Fin k ⊕ Fin k ≃ Fin (k+k) := finSumFinEquiv
  constructor
  · apply Matrix.ext
    intro i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    let M := fromBlocks (0 : Sq k) (1 : Sq k) (-1 : Sq k) (0 : Sq k)
    change M (e.symm (e j)) (e.symm (e i)) = -M (e.symm (e i)) (e.symm (e j))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    cases i <;> cases j <;> simp [M,Matrix.one_apply,eq_comm]
  · intro x
    funext i
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i <;> simp only [e,quarter_apply,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply]
  · intro x
    unfold energy
    rw [← Equiv.sum_comp e (fun i => ‖(quarter k *ᵥ x) i‖^2),
      ← Equiv.sum_comp e (fun i => ‖x i‖^2),Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [e,quarter_apply,Sum.elim_inl,Sum.elim_inr,norm_neg,add_comm]

/-- Weighted squared mismatch and agreement readings on the original wires. -/
def loss (J : Sq n) (a b : ℝ) (x y : Fin n → ℂ) :=
  a * energy (y - J *ᵥ x) + b * energy (y + J *ᵥ x)

private theorem para (x y : Fin n → ℂ) :
    energy (x+y) + energy (x-y) = 2 * (energy x + energy y) := by
  unfold energy
  simp only [Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => parallelogram_law_with_norm ℂ (x i) (y i)

/-- The low spectral subspace is the graph of the rotation. The excess
over its price measures precisely the squared mismatch. -/
theorem split (t : Rotation J) (a b : ℝ) (x y : Fin n → ℂ) :
    loss J a b x y = 2*b*(energy x + energy y) + (a-b)*energy (y-J *ᵥ x) := by
  have h := para y (J *ᵥ x)
  rw [t.iso] at h
  unfold loss
  linear_combination b*h

/-- All n-planes in the 2n wires, represented by arbitrary injective
stacked frames. Cap the Rayleigh quotient simultaneously on the plane. -/
def Relaxed (J : Sq n) (a b r : ℝ) :=
  ∃ X Y : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ),
    Function.Injective (fun v => (X v,Y v)) ∧
      ∀ v, loss J a b (X v) (Y v) ≤ r * (energy (X v) + energy (Y v))

private theorem positive {x : Fin n → ℂ} (e : x ≠ 0) : 0 < energy x := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp e
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,pow_pos (norm_pos_iff.mpr h) _⟩

/-- Exact unrestricted spectral price in positive even dimension. -/
theorem planePrice (t : Rotation J) (hn : 0 < n) (w : b ≤ a) :
    IsLeast {r | Relaxed J a b r} (2*b) := by
  constructor
  · refine ⟨LinearMap.id,J.mulVecLin,fun u v e => congrArg Prod.fst e,fun v => ?_⟩
    simp [split t,energy]
  rintro r ⟨X,Y,h,e⟩
  let v : Fin n → ℂ := Pi.single ⟨0,hn⟩ 1
  have m : 0 < energy (X v) + energy (Y v) := by
    by_cases ex : X v = 0
    · have ne : Y v ≠ 0 := by
        intro ey
        have ez : v = 0 := h (by simp [ex,ey])
        simpa [v] using congrFun ez ⟨0,hn⟩
      simpa [ex,show energy (0 : Fin n → ℂ) = 0 by simp [energy]] using positive ne
    exact add_pos_of_pos_of_nonneg (positive ex) (by unfold energy; positivity)
  have d := e v
  rw [split t] at d
  exact (mul_le_mul_iff_left₀ m).mp (le_trans
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr w) (by unfold energy; positivity))) d)

end Incidence.Pure.Monitor
