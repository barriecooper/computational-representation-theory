module

public import CRT.Algebraic.Observation.PrefixBank

/-!
# Relaxing the null hub

Without private control a product can carry two mixed directions.
With private control a second determinant restores the original exponent.
-/

@[expose] public section
noncomputable section
namespace Incidence.Triangular
open ProductWitnessTangent ProjectiveProductPrograms Radial MvPolynomial Matrix
variable {n k : ℕ}

/-- Without any hub constraint, the mixed rank still cannot exceed
twice the number of products. -/
theorem softRank (p : TupleProgram (n+n) k Unit) :
    (table n p).rank ≤ 2*k :=
  (Matrix.rank_submatrix_le _ _ _).trans (quadraticPolarization_rank_le p ())

/-- Pack two mixed directions per product. The hub block shrinks
quadratically in the scale and the private block grows reciprocally. -/
theorem pack (L R : Matrix (Fin (2*k)) (Fin n) ℂ) (t : ℂ) (z : t ≠ 0) :
    ∃ p : TupleProgram (n+n) k Unit, table n p = L.transpose * R ∧
      (quadraticPolarization (p.output ())).submatrix (Fin.castAdd n) (Fin.castAdd n) =
        (t^2) • (L.transpose * L) ∧
      (quadraticPolarization (p.output ())).submatrix (Fin.natAdd n) (Fin.natAdd n) =
        (t⁻¹^2) • (R.transpose * R) ∧ (p.output ()).IsHomogeneous 2 := by
  let W : Matrix (Fin (2*k)) (Fin (n+n)) ℂ :=
    Matrix.of fun i => Fin.append (fun j => t * L i j) (fun j => t⁻¹ * R i j)
  let A := W.transpose * W
  have s : A.IsSymm := by rw [IsSymm]; simp [A]
  have r : A.rank ≤ 2*k := (Matrix.rank_mul_le_right _ W).trans (by simpa using W.rank_le_card_height)
  have h := matrixHom A
  obtain ⟨p,hp⟩ := (quadratic_exact_iff_rank (t := k) h.totalDegree_le).mpr (by
    rw [quadraticPolarization,homogeneousComponent_eq_self h,polar_matrix A s]
    exact r)
  have e : quadraticPolarization (p.output ()) = A := by
    rw [hp,quadraticPolarization,homogeneousComponent_eq_self h,polar_matrix A s]
  refine ⟨p,?_,?_,?_,hp.symm ▸ h⟩
  all_goals
    simp only [table,e]
    ext i j
    simp only [A,W,Matrix.mul_apply,Matrix.submatrix_apply,Matrix.transpose_apply,
      Matrix.of_apply,Fin.append_left,Fin.append_right,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    field_simp

private theorem blockBound {ε H : ℝ} (M E : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (r : M.rank ≤ 2*k) (kn : k ≤ n) (p : 0 ≤ ε) (q : ε ≤ H)
    (m : ∀ i j, ‖M i j‖ ≤ H) (e : ∀ i j, ‖E i j‖ ≤ ε) (h : (M + E).det = 1) :
    1 ≤ cost (n+n) * H^(2*k) * ε^(2*(n-k)) := by
  let b : Fin n ⊕ Fin n ≃ Fin (n+n) := finSumFinEquiv
  have a := perturb (reindex b b E) (M := reindex b b M) (k := 2*k)
    (by rwa [Matrix.rank_reindex]) (by omega) p q
    (fun i j => m (b.symm i) (b.symm j)) (fun i j => e (b.symm i) (b.symm j))
  rw [show reindex b b M + reindex b b E = reindex b b (M+E) from rfl,
    det_reindex_self,h,norm_one,show n+n-2*k = 2*(n-k) by omega] at a
  exact a

/-- The original exponent survives a hub error at prefix scale
provided the private block is capped at reverse scale. -/
theorem guarded {ε H : ℝ} (p : TupleProgram (n+n) k Unit)
    (q : k ≤ n) (l : 0 ≤ ε) (u : ε ≤ 1) (v : 1 ≤ H)
    (a : Control (table n p) ε H)
    (hub : ∀ i j : Fin n, ‖quadraticPolarization (p.output ())
      (Fin.castAdd n i) (Fin.castAdd n j)‖ ≤ ε)
    (priv : ∀ i j : Fin n, ‖quadraticPolarization (p.output ())
      (Fin.natAdd n i) (Fin.natAdd n j)‖ ≤ H) :
    1 ≤ cost (n+n) * H^(2*k) * ε^(2*(n-k)) := by
  let A := quadraticPolarization (p.output ())
  let B := table n p
  let D := A.submatrix (Fin.natAdd n) (Fin.natAdd n)
  let M := A.submatrix (Sum.elim (Fin.castAdd n) (Fin.natAdd n))
    (Sum.elim (Fin.natAdd n) (Fin.castAdd n))
  let T := Matrix.of fun i j => if i < j then 0 else B i j
  let F := fromBlocks T 0 D T.transpose
  have s : A.IsSymm := polarization_isSymm _
  have b (i j : Fin n) : ‖B i j‖ ≤ H := by
    rcases lt_trichotomy i j with h|h|h
    · exact (a.upper i j h).trans (u.trans v)
    · subst j; simpa [B,a.diag] using v
    exact a.lower i j h
  have diff (i j) : ‖T i j - B i j‖ ≤ ε := by
    by_cases h : i < j
    · simpa [T,h] using (show ‖B i j‖ ≤ ε from a.upper i j h)
    simpa [T,h] using l
  have eq (i j) : M (.inr i) (.inr j) = B j i := s.apply _ _
  apply blockBound M (F-M) ((A.rank_submatrix_le _ _).trans (quadraticPolarization_rank_le p ()))
    q l (u.trans v)
  · rintro (i|i) (j|j)
    · exact b i j
    · exact (hub i j).trans (u.trans v)
    · exact priv i j
    rw [eq]
    exact b j i
  · rintro (i|i) (j|j)
    · exact diff i j
    · change ‖(0 : ℂ) - _‖ ≤ ε
      rw [zero_sub,norm_neg]
      exact hub i j
    · change ‖D i j - D i j‖ ≤ ε
      simpa using l
    rw [Matrix.sub_apply,eq]
    exact diff j i
  · have h : T.IsLowerTriangular := fun i j e => by simp [T,show i < j from e]
    rw [add_sub_cancel]
    unfold F
    rw [det_fromBlocks_zero₁₂,det_transpose,det_of_isLowerTriangular _ h]
    simp [T,B,a.diag]


open Module

private theorem splitTable {M : Matrix (Fin n) (Fin n) ℂ} (a : M.rank ≤ 2*k) :
    ∃ L R : Matrix (Fin (2*k)) (Fin n) ℂ, L.transpose * R = M := by
  have b : finrank ℂ (LinearMap.range M.mulVecLin) ≤ finrank ℂ (Fin (2*k) → ℂ) := by
    rw [Module.finrank_pi,Fintype.card_fin]
    exact a
  obtain ⟨f,h⟩ := finrank_le_iff_exists_linearMap.mp b
  obtain ⟨g,e⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  let U := (LinearMap.range M.mulVecLin).subtype.comp g
  let W := f.comp M.mulVecLin.rangeRestrict
  have eq : U.comp W = Matrix.toLin' M := by
    unfold U W
    apply LinearMap.ext
    intro x
    exact congrArg Subtype.val (DFunLike.congr_fun e (M.mulVecLin.rangeRestrict x))
  refine ⟨(LinearMap.toMatrix' U).transpose,LinearMap.toMatrix' W,?_⟩
  rw [Matrix.transpose_transpose,← LinearMap.toMatrix'_comp,eq,LinearMap.toMatrix'_toLin']

/-- Every strictly positive hub tolerance changes the exact mixed table
threshold to twice the budget when private responses are unrestricted. -/
theorem softPrice (M : Matrix (Fin n) (Fin n) ℂ) {δ : ℝ} (d : 0 < δ) :
    (∃ p : TupleProgram (n+n) k Unit, table n p = M ∧
      ∀ i j : Fin n, ‖quadraticPolarization (p.output ())
        (Fin.castAdd n i) (Fin.castAdd n j)‖ ≤ δ) ↔ M.rank ≤ 2*k := by
  constructor
  · rintro ⟨p,rfl,_⟩
    exact softRank p
  intro a
  obtain ⟨L,R,rfl⟩ := splitTable a
  let b (i : Fin n) := ∑ j, ‖(L.transpose * L) i j‖
  let C := 1 + ∑ i, b i
  have u (i) : 0 ≤ b i := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have c : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => u i)
  let t := Real.sqrt (δ/C)
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos d c)
  obtain ⟨p,e,g,_⟩ := pack L R t (by exact_mod_cast ht.ne')
  refine ⟨p,e,fun i j => ?_⟩
  have l : ‖(L.transpose * L) i j‖ ≤ b i :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have m : b i ≤ C := (Finset.single_le_sum (fun a _ => u a) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)
  change ‖((quadraticPolarization (p.output ())).submatrix (Fin.castAdd n)
    (Fin.castAdd n)) i j‖ ≤ δ
  rw [g,Matrix.smul_apply,smul_eq_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos ht,show t^2 = δ/C from Real.sq_sqrt (div_pos d c).le]
  exact (mul_le_mul_of_nonneg_left (l.trans m) (div_pos d c).le).trans
    (div_mul_cancel₀ δ c.ne').le

end Incidence.Triangular
