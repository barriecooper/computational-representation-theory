module

public import CRT.Algebraic.Deformation.Lifting.JointQuadraticResources
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Limits of mixed contractions

Each product contributes at most two to the rank of every output combination.
-/

@[expose] public section

namespace Incidence.BilinearTensor

open ProductWitnessTangent ProjectiveProductPrograms
open scoped Matrix

theorem rank_weighted_pairs {J : Type*} [Fintype J]
    (u v : J → Fin m → ℂ) (x y : J → Fin n → ℂ) (c : J → ℂ) :
    (show Matrix (Fin m) (Fin n) ℂ from fun i j =>
      ∑ s, c s * (u s i*x s j + v s i*y s j)).rank ≤ 2 * Fintype.card J := by
  let A : Matrix (Fin m) (J ⊕ J) ℂ :=
    fun i => Sum.elim (fun s => c s*u s i) (fun s => c s*v s i)
  let B : Matrix (J ⊕ J) (Fin n) ℂ := fun z j => Sum.elim (fun s => x s j) (fun s => y s j) z
  have he : (show Matrix (Fin m) (Fin n) ℂ from fun i j =>
      ∑ s, c s * (u s i*x s j + v s i*y s j)) = A*B := by
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_sum_type,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    change _ = c s*u s i*x s j+c s*v s i*y s j
    ring
  rw [he]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa [two_mul] using A.rank_le_card_width)

/-- The mixed matrix obtained by a linear combination of output slices. -/
def mixedContraction (T : Tensor m n k) (a : Fin k → ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  fun u v => ∑ i, a i * T i u v

theorem continuous_mixedContraction :
    Continuous (fun p : Tensor m n k × (Fin k → ℂ) => mixedContraction p.1 p.2) := by
  apply continuous_matrix
  intro u v
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp continuous_snd).mul
    ((continuous_apply v).comp ((continuous_apply u).comp ((continuous_apply i).comp continuous_fst)))

theorem isClosed_matrix_rank_le {ι κ : Type*} [Fintype ι] [Fintype κ] (q : ℕ) :
    IsClosed {M : Matrix ι κ ℂ | M.rank ≤ q} := by
  have he : {M : Matrix ι κ ℂ | M.rank ≤ q} =
      ⋂ rows : Fin (q+1) → ι, ⋂ cols : Fin (q+1) → κ,
        {M | (M.submatrix rows cols).det = 0} := by
    ext M
    simp [rank_le_iff_minors_zero]
  rw [he]
  exact isClosed_iInter fun rows => isClosed_iInter fun cols =>
    isClosed_eq ((continuous_id.matrix_submatrix rows cols).matrix_det) continuous_const

theorem isClosed_mixedContraction_rank (q : ℕ) :
    IsClosed {p : Tensor m n k × (Fin k → ℂ) | (mixedContraction p.1 p.2).rank ≤ q} :=
  (isClosed_matrix_rank_le q).preimage continuous_mixedContraction

theorem isClosed_exists_unit_mixedContraction (q : ℕ) :
    IsClosed {T : Tensor m n k | ∃ a : Fin k → ℂ, ‖a‖ = 1 ∧ (mixedContraction T a).rank ≤ q} := by
  let S := Metric.sphere (0 : Fin k → ℂ) 1
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let f : Tensor m n k × S → Tensor m n k × (Fin k → ℂ) :=
    fun p => (p.1, p.2.val)
  have hf : Continuous f := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  convert isClosedMap_fst_of_compactSpace _ ((isClosed_mixedContraction_rank q).preimage hf) using 1
  ext T
  constructor
  · rintro ⟨a, ha, hr⟩
    exact ⟨(T, ⟨a, by simpa [S, Metric.mem_sphere, dist_zero_right] using ha⟩), hr, rfl⟩
  · rintro ⟨⟨U, a⟩, hr, rfl⟩
    exact ⟨a.val, by simp [S], hr⟩

private theorem exists_unit_kernel (W : Matrix (Fin s) (Fin k) ℂ) (h : s < k) :
    ∃ a : Fin k → ℂ, ‖a‖ = 1 ∧ W *ᵥ a = 0 := by
  let L := W.mulVecLin
  have hsum := L.finrank_range_add_finrank_ker
  have hr : Module.finrank ℂ L.range ≤ s := by simpa using L.range.finrank_le
  have hd : 0 < Module.finrank ℂ L.ker := by
    simp at hsum
    omega
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hd
  have hv' : (v : Fin k → ℂ) ≠ 0 := fun he => hv (Subtype.ext he)
  let z : ℂ := ((‖(v : Fin k → ℂ)‖ : ℝ) : ℂ)⁻¹
  refine ⟨z • v.val, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv')]
  · change L (z • v.val) = 0
    rw [map_smul, LinearMap.mem_ker.mp v.property, smul_zero]

/-- Common quadratic generators give a rank bound after a prescribed
initial segment of readout weights is annihilated. -/
theorem contraction_rank_of_pairs (T : Tensor m n k)
    (c : Fin k → Fin t → ℂ) (u v : Fin t → Fin m → ℂ) (x y : Fin t → Fin n → ℂ)
    (he : ∀ i p q, T i p q = ∑ j, c i j * (u j p*x j q+v j p*y j q))
    (a : Fin k → ℂ) (hs : s ≤ t)
    (hz : ∀ j : Fin s, ∑ i, a i * c i (Fin.castLE hs j) = 0) :
    (mixedContraction T a).rank ≤ 2*(t-s) := by
  let w (j : Fin t) := ∑ i, a i * c i j
  let e : Fin (s+(t-s)) ≃ Fin t := finCongr (Nat.add_sub_of_le hs)
  let j' (j : Fin (t-s)) : Fin t := e (Fin.natAdd s j)
  have hR : mixedContraction T a =
      (show Matrix (Fin m) (Fin n) ℂ from fun p q =>
        ∑ j, w (j' j) * (u (j' j) p*x (j' j) q+v (j' j) p*y (j' j) q)) := by
    ext p q
    change (∑ i, a i * T i p q) = _
    have hswap : (∑ i, a i * T i p q) =
        ∑ j, w j * (u j p*x j q+v j p*y j q) := by
      simp only [he, Finset.mul_sum, w, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [hswap, ← e.sum_comp, Fin.sum_univ_add]
    have hz' (j : Fin s) : w (e (Fin.castAdd (t-s) j)) = 0 := by
      have hidx : e (Fin.castAdd (t-s) j) = Fin.castLE hs j := Fin.ext rfl
      rw [hidx]
      exact hz j
    simp [hz',j']
  rw [hR]
  simpa using rank_weighted_pairs (u ∘ j') (v ∘ j') (x ∘ j') (y ∘ j') (w ∘ j')

/-- Eliminate any number of generators smaller than the number of outputs.
A unit contraction survives even if the outputs themselves are dependent. -/
theorem actual_mixed_has_unit_contraction (p : TupleProgram (m+n) t (Fin k))
    (hs : s ≤ t) (hk : s < k) :
    ∃ a : Fin k → ℂ, ‖a‖ = 1 ∧ (mixedContraction (tensorOfOutput p) a).rank ≤ 2*(t-s) := by
  classical
  obtain ⟨c, l, r, he⟩ := actual_mixedCoefficient_decomposition p
  let W : Matrix (Fin s) (Fin k) ℂ := fun j i => c i (Fin.castLE hs j)
  obtain ⟨a, ha, hz⟩ := exists_unit_kernel W hk
  refine ⟨a,ha,contraction_rank_of_pairs _ c
    (fun j i => l j (Fin.castAdd n i)) (fun j i => r j (Fin.castAdd n i))
    (fun j i => r j (Fin.natAdd m i)) (fun j i => l j (Fin.natAdd m i)) he a hs ?_⟩
  intro j
  have hh := congrFun hz j
  simpa [Matrix.mulVec,dotProduct,W,mul_comm] using hh

/-- A necessary closed direction condition for the actual mixed border image. -/
theorem mixedBorder_has_unit_contraction (T : Tensor m n k)
    (h : T ∈ closure (Set.range (@tensorOfOutput m n t k))) (hs : s ≤ t) (hk : s < k) :
    ∃ a : Fin k → ℂ, ‖a‖ = 1 ∧ (mixedContraction T a).rank ≤ 2*(t-s) := by
  apply closure_minimal _ (isClosed_exists_unit_mixedContraction _) h
  rintro _ ⟨p, rfl⟩
  exact actual_mixed_has_unit_contraction p hs hk

/-- Flatten the outputs, keeping one row for each slice. -/
def mixedOutputFlattening (T : Tensor m n k) : Matrix (Fin k) (Fin m × Fin n) ℂ :=
  fun i uv => T i uv.1 uv.2

theorem mixedBorder_output_rank (T : Tensor m n k)
    (h : T ∈ closure (Set.range (@tensorOfOutput m n t k))) :
    (mixedOutputFlattening T).rank ≤ t := by
  have hc : Continuous (@mixedOutputFlattening m n k) := by
    apply continuous_matrix
    intro i uv
    exact (continuous_apply uv.2).comp ((continuous_apply uv.1).comp (continuous_apply i))
  apply closure_minimal _ ((isClosed_matrix_rank_le t).preimage hc) h
  rintro _ ⟨p, rfl⟩
  obtain ⟨c,l,r,he⟩ := actual_mixedCoefficient_decomposition p
  let C : Matrix (Fin k) (Fin t) ℂ := c
  let D : Matrix (Fin t) (Fin m × Fin n) ℂ := fun s uv =>
    l s (Fin.castAdd n uv.1)*r s (Fin.natAdd m uv.2) +
      r s (Fin.castAdd n uv.1)*l s (Fin.natAdd m uv.2)
  change (mixedOutputFlattening (tensorOfOutput p)).rank ≤ t
  have hm : mixedOutputFlattening (tensorOfOutput p) = C * D := by
    ext i uv
    rw [Matrix.mul_apply]
    exact he i uv.1 uv.2
  rw [hm]
  exact (Matrix.rank_mul_le_left C D).trans (Matrix.rank_le_width C)

/-- Independent output slices exclude all budgets below their number. -/
theorem mixedBorder_budget_ge_outputs (T : Tensor m n k)
    (h : T ∈ closure (Set.range (@tensorOfOutput m n t k)))
    (hi : LinearIndependent ℂ (mixedOutputFlattening T).row) : k ≤ t := by
  simpa [hi.rank_matrix] using mixedBorder_output_rank T h

def threeSliceDiagonal (a : Fin 3 → ℂ) : Fin 6 → ℂ :=
  ![a 0, a 1, a 2, a 0+a 1, a 1+a 2, a 0+a 2]

/-- A three-dimensional diagonal space in six rows and columns. -/
def threeSliceDiagonalTensor : Tensor 6 6 3 :=
  fun i => Matrix.diagonal (threeSliceDiagonal (Pi.single i 1))

private theorem threeSliceDiagonal_rank (a : Fin 3 → ℂ) (ha : a ≠ 0) :
    3 ≤ (Matrix.diagonal (threeSliceDiagonal a)).rank := by
  classical
  have lower (f : Fin 3 → Fin 6) (hf : Function.Injective f)
      (hg : ∀ i, threeSliceDiagonal a (f i) ≠ 0) :
      3 ≤ (Matrix.diagonal (threeSliceDiagonal a)).rank := by
    rw [Matrix.rank_diagonal]
    simpa using Fintype.card_le_of_injective
      (fun i => (⟨f i, hg i⟩ : {j // threeSliceDiagonal a j ≠ 0}))
      (fun _ _ h => hf (congrArg Subtype.val h))
  by_cases h0 : a 0 = 0 <;> by_cases h1 : a 1 = 0 <;> by_cases h2 : a 2 = 0
  · exfalso
    apply ha
    funext i
    fin_cases i <;> assumption
  · apply lower ![2,4,5] (by decide)
    intro i
    fin_cases i <;> simp [threeSliceDiagonal,h0,h1,h2]
  · apply lower ![1,3,4] (by decide)
    intro i
    fin_cases i <;> simp [threeSliceDiagonal,h0,h1,h2]
  · apply lower ![1,2,3] (by decide)
    intro i
    fin_cases i <;> simp [threeSliceDiagonal,h0,h1,h2]
  · apply lower ![0,3,5] (by decide)
    intro i
    fin_cases i <;> simp [threeSliceDiagonal,h0,h1,h2]
  · apply lower ![0,2,3] (by decide)
    intro i
    fin_cases i <;> simp [threeSliceDiagonal,h0,h1,h2]
  · apply lower ![0,1,4] (by decide)
    intro i
    fin_cases i <;> simp [threeSliceDiagonal,h0,h1,h2]
  · apply lower ![0,1,2] (by decide)
    intro i
    fin_cases i <;> simp [threeSliceDiagonal,h0,h1,h2]

theorem threeSliceDiagonal_not_border_three :
    threeSliceDiagonalTensor ∉ closure (Set.range (@tensorOfOutput 6 6 3 3)) := by
  intro h
  obtain ⟨a,ha,hr⟩ := mixedBorder_has_unit_contraction _ h
    (s := 2) (by decide) (by decide)
  have he : mixedContraction threeSliceDiagonalTensor a = Matrix.diagonal (threeSliceDiagonal a) := by
    ext u v
    by_cases huv : u = v
    · subst v
      fin_cases u <;>
        simp [mixedContraction,threeSliceDiagonalTensor,threeSliceDiagonal,Fin.sum_univ_three,
          Pi.single_apply]
    · simp [mixedContraction,threeSliceDiagonalTensor,Matrix.diagonal_apply_ne _ huv]
  rw [he] at hr
  have hne : a ≠ 0 := fun hz => by simp [hz] at ha
  have hr' := threeSliceDiagonal_rank a hne
  omega

/-- The three-slice obstruction passes even the separated six-product test. -/
theorem threeSliceDiagonal_separated_six : threeSliceDiagonalTensor ∈ costImage 6 6 3 6 := by
  classical
  let d : Decomposition 6 6 3 6 :=
    ⟨fun s => Pi.single s 1, fun s => Pi.single s 1,
      fun i s => threeSliceDiagonalTensor i s s⟩
  refine ⟨d,funext fun i => funext fun u => funext fun v => ?_⟩
  by_cases huv : u = v
  · subst v
    simp [d,Decomposition.tensor,Pi.single_apply]
  · rw [show threeSliceDiagonalTensor i u v = 0 from Matrix.diagonal_apply_ne _ huv]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hsu : u = s
    · have hsv : v ≠ s := fun he => huv (hsu.trans he.symm)
      simp [d,hsu,hsv]
    · simp [d,Pi.single_apply,hsu]

end Incidence.BilinearTensor
