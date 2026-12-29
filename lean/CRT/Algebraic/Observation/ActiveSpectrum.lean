module

public import CRT.Algebraic.Observation.KernelPlane
public import CRT.Algebraic.Observation.KernelFrames

/-!
# Active singular coordinates of a rectangular mixed table

Diagonalize the domain Gram operator. Normalize the images only
on its positive part, with an explicit rank check for the truncation.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Kernel
open Module Matrix LinearMap
open scoped InnerProductSpace
variable {m n r : ℕ}

/-- The active singular list in decreasing order, with multiplicity. -/
def active (B : Rect m n) (i : Fin B.rank) : ℝ := B.toEuclideanLin.singularValues i

private theorem dim (B : Rect m n) :
    finrank ℂ B.toEuclideanLin.range = B.rank :=
  (B.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun (Fin m) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis).symm

/-- No zero singular values remain on the active ports. -/
theorem positive (B : Rect m n) (i : Fin B.rank) : 0 < active B i := by
  rw [active,LinearMap.singularValues_pos_iff_lt_finrank_range,dim]
  exact i.isLt

/-- The Gram eigenbasis uses decreasing singular order. -/
theorem decreasing (B : Rect m n) : Antitone (active B) :=
  fun _ _ a => B.toEuclideanLin.singularValues_antitone a

private def columns (x : Fin r → Port n) : Rect n r := of fun i j => x j i

private theorem gram {x : Fin r → Port n} (a : Orthonormal ℂ x) :
    (columns x)ᴴ * columns x = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  have t := orthonormal_iff_ite.mp a i j
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct] at t
  simpa [columns,mul_comm] using t

/-- Thin complex SVD in matrix form, including rank zero. -/
theorem thin (B : Rect m n) :
    ∃ (U : Rect m B.rank) (V : Rect n B.rank),
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ B = U * spectrum (active B) * Vᴴ := by
  let F := B.toEuclideanLin
  have hn : finrank ℂ (Port n) = n := by simp [Port]
  have r : B.rank ≤ n := by simpa using B.rank_le_card_width
  let j := Fin.castLE r
  let H := F.isSymmetric_adjoint_comp_self
  let b := H.eigenvectorBasis hn
  let s := active B
  let y := fun i => b (j i)
  let x := fun i => (s i : ℂ)⁻¹ • F (y i)
  have eig (i : Fin n) : F.adjoint (F (b i)) = ((F.singularValues i ^ 2 : ℝ) : ℂ) • b i := by
    rw [F.sq_singularValues_fin hn]
    exact H.apply_eigenvectorBasis hn i
  have hy : Orthonormal ℂ y := b.orthonormal.comp j (Fin.castLE_injective r)
  have hx : Orthonormal ℂ x := by
    rw [orthonormal_iff_ite]
    intro i l
    have e : F.adjoint (F (y l)) = ((s l : ℂ)^2) • y l := by
      rw [← Complex.ofReal_pow]
      exact eig (j l)
    simp only [x,inner_smul_left,inner_smul_right,← adjoint_inner_right F,e,
      orthonormal_iff_ite.mp hy,map_inv₀,Complex.conj_ofReal]
    split
    · subst l
      have a : (s i : ℂ) ≠ 0 := by exact_mod_cast (positive B i).ne'
      field_simp
    · ring
  refine ⟨columns x,columns y,gram hx,gram hy,?_⟩
  have z (i : Fin n) (hi : i ∉ Set.range j) : F (b i) = 0 := by
    have t : F.singularValues i = 0 := by
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,dim]
      exact le_of_not_gt fun a => hi ⟨⟨i.val,a⟩,rfl⟩
    have u : ⟪F (b i), F (b i)⟫_ℂ = 0 := by rw [← adjoint_inner_right F,eig,t]; simp
    exact inner_self_eq_zero.mp u
  apply Matrix.ext
  intro i l
  let v := EuclideanSpace.single l (1 : ℂ)
  have a := congrArg F (b.sum_repr v)
  rw [map_sum] at a
  have t : (F v) i = B i l := by
    change (B *ᵥ Pi.single l 1) i = _
    simp
  have aa := congrArg (WithLp.linearEquiv 2 ℂ (Fin m → ℂ)) a
  rw [map_sum] at aa
  have hh := congrFun aa i
  rw [Finset.sum_apply] at hh
  rw [← t,← show _ = (F v) i from hh,Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective j (Fin.castLE_injective r)
  · intro k hk
    rw [map_smul,z k hk,smul_zero]
    rfl
  intro k
  have q : (s k : ℂ) ≠ 0 := by exact_mod_cast (positive B k).ne'
  unfold v
  rw [spectrum,Matrix.mul_diagonal,map_smul,OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.inner_single_right]
  simp [columns,x,y,s,PiLp.smul_apply]
  unfold s at q
  field_simp

end Incidence.Pure.Kernel
