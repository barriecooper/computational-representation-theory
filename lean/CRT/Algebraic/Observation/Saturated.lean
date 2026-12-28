module

public import CRT.Algebraic.Observation.PureCaps

/-!
# Entrywise obstruction at a saturated mixed block

If the mixed data alone fill all rank slots, every bottom equation
is forced by the top equations. This gives a determinant identity
without any coordinate rotation.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure
open Module Matrix
variable {n k : ℕ} {A B D : Sq n}

/-- Eliminate the private variable at an invertible mixed block. -/
theorem forced (h : Fits A B D k) (e : 2*k ≤ n) (b : B.det ≠ 0) :
    D * B⁻¹ * A = B.transpose := by
  let M := block A B D
  let T := M.submatrix Sum.inl id
  have l : LinearMap.ker M.mulVecLin ≤ LinearMap.ker T.mulVecLin := by
    intro x hx
    exact funext fun i => congrFun (LinearMap.mem_ker.mp hx) (.inl i)
  have u := T.rank_submatrix_le id Sum.inr
  change B.rank ≤ T.rank at u
  rw [Matrix.rank_of_det_ne_zero b,Fintype.card_fin] at u
  have eq : LinearMap.ker M.mulVecLin = LinearMap.ker T.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le l
    have a := M.mulVecLin.finrank_range_add_finrank_ker
    have d := T.mulVecLin.finrank_range_add_finrank_ker
    change M.rank + _ = _ at a
    change T.rank + _ = _ at d
    have r : M.rank ≤ n := h.2.2.trans e
    omega
  apply Matrix.ext_of_mulVec_single
  intro i
  let x : Fin n → ℂ := Pi.single i 1
  let y := B⁻¹ *ᵥ A *ᵥ x
  let w := Sum.elim x (-y)
  have a : A *ᵥ x + B *ᵥ (-y) = 0 := by
    unfold y
    rw [mulVec_neg,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr b),
      one_mulVec,add_neg_cancel]
  have z : M *ᵥ w = 0 := by
    change M.mulVecLin w = 0
    apply LinearMap.mem_ker.mp
    rw [eq]
    apply LinearMap.mem_ker.mpr
    funext j
    change (M *ᵥ w) (.inl j) = 0
    unfold M
    rw [block,fromBlocks_mulVec]
    exact congrFun a j
  unfold M at z
  rw [block,fromBlocks_mulVec] at z
  have g : B.transpose *ᵥ x + D *ᵥ (-y) = 0 := funext fun j => congrFun z (.inr j)
  rw [mulVec_neg,← sub_eq_add_neg,sub_eq_zero] at g
  rw [← mulVec_mulVec,← mulVec_mulVec]
  exact g.symm

/-- The determinant of the mixed block is bounded by both pure volumes. -/
theorem volume (h : Fits A B D k) (e : 2*k ≤ n) (b : B.det ≠ 0) :
    A.det * D.det = B.det ^ 2 := by
  have m := congrArg Matrix.det (forced h e b)
  rw [det_mul,det_mul,det_transpose] at m
  calc
    _ = D.det * B⁻¹.det * A.det * B.det := by
      rw [show D.det * B⁻¹.det * A.det * B.det =
        A.det * D.det * (B⁻¹.det * B.det) by ring,
        det_nonsing_inv_mul_det _ (isUnit_iff_ne_zero.mpr b),mul_one]
    _ = _ := by rw [m,sq]

/-- In the identity case the entrywise dimension factor is n. -/
theorem identityLower {δ P : ℝ} (h : Buys (1 : Sq n) k δ P)
    (e : 2*k ≤ n) (a : 0 < n) :
    1 ≤ (n : ℝ) * (δ*P) := by
  obtain ⟨A,D,f,c,d⟩ := h
  have u := forced f e (by simp)
  simp only [transpose_one,inv_one,mul_one] at u
  let i : Fin n := ⟨0,a⟩
  have g : ∑ j, D i j * A j i = 1 := by rw [← Matrix.mul_apply,u,Matrix.one_apply_eq]
  calc
    _ = ‖∑ j, D i j * A j i‖ := by rw [g,norm_one]
    _ ≤ _ := (norm_sum_le _ _).trans (by
      have v (j) : ‖D i j * A j i‖ ≤ δ*P := by
        rw [norm_mul,mul_comm δ]
        exact mul_le_mul (d i j) (c j i) (norm_nonneg _) ((norm_nonneg _).trans (d i j))
      simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => v j)

private theorem smallDet {F : Sq 2} {a : ℝ} (c : Cap F a) :
    ‖F.det‖ ≤ 2 * a^2 := by
  have b (i j l m) : ‖F i j * F l m‖ ≤ a^2 := by
    rw [norm_mul,sq]
    exact mul_le_mul (c i j) (c l m) (norm_nonneg _) ((norm_nonneg _).trans (c i j))
  rw [det_fin_two,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (b _ _ _ _) (b _ _ _ _))

/-- Sharp at the identity. An upper tolerance and reverse leakage
can together absorb only their product in this obstruction. -/
theorem prefixLower {M : Sq 2} {δ P ε H : ℝ} (c : Triangular.Control M ε H)
    (h : Buys M 1 δ P) : 1 ≤ ε*H + 2*(δ*P) := by
  obtain ⟨A,D,f,a,d⟩ := h
  have p := (norm_nonneg _).trans (a 0 0)
  have q := (norm_nonneg _).trans (d 0 0)
  have v : ‖M.det‖ ≤ 2*(δ*P) := by
    by_cases z : M.det = 0
    · rw [z,norm_zero]; positivity
    have t := congrArg norm (volume f (by decide) z)
    rw [norm_mul,norm_pow] at t
    apply le_of_sq_le_sq _ (by positivity)
    rw [← t]
    exact (mul_le_mul (smallDet a) (smallDet d) (norm_nonneg _) (by positivity)).trans
      (by apply le_of_eq; ring)
  have b := c.upper 0 1 (by decide)
  have u : ‖M 0 1 * M 1 0‖ ≤ ε*H := by
    rw [norm_mul]
    exact mul_le_mul b (c.lower 1 0 (by decide)) (norm_nonneg _) ((norm_nonneg _).trans b)
  have e : M 0 1 * M 1 0 + M.det = 1 := by rw [det_fin_two,c.diag,c.diag]; ring
  have r := (norm_add_le (M 0 1 * M 1 0) M.det).trans (add_le_add u v)
  rwa [e,norm_one] at r

end Incidence.Pure
