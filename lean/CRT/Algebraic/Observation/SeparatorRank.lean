module

public import CRT.Algebraic.Observation.PairCompletion

/-!
# Rank spent across a separator

Restriction to a bag loses at least as many dimensions on all rows as
on the separator rows. Symmetry makes the intermediate loss count twice.
-/

@[expose] public section
noncomputable section
namespace Incidence.Radial
open Module Submodule
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]

omit [Fintype J] in
private theorem splitDim (U : Submodule ℂ (I → ℂ)) (P : (I → ℂ) →ₗ[ℂ] (J → ℂ)) :
    finrank ℂ (U.map P) + finrank ℂ (U ⊓ LinearMap.ker P : Submodule ℂ (I → ℂ)) =
      finrank ℂ U := by
  have e := (P.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← finrank_map_subtype_eq, map_comap_eq, U.range_subtype] at e
  exact e

private def rows (M : Matrix I I ℂ) (b : J → I) :=
  span ℂ (Set.range (M.submatrix b id).row)

omit [Fintype I] in
private theorem projectRows (M : Matrix I I ℂ) (b : J → I) (s : H → I) :
    finrank ℂ ((rows M s).map (LinearMap.funLeft ℂ ℂ b)) =
      (M.submatrix s b).rank := by
  rw [rows, map_span, ← Set.range_comp, Matrix.rank_eq_finrank_span_row]
  rfl

private theorem loss (M : Matrix I I ℂ) (b : J → I) (s : H → I) {L : Type} [Fintype L] (t : L → I)
    (h : rows M s ≤ rows M t) :
    (M.submatrix s id).rank + (M.submatrix t b).rank ≤
      (M.submatrix t id).rank + (M.submatrix s b).rank := by
  let P := LinearMap.funLeft ℂ ℂ b
  have a := splitDim (rows M s) P
  have c := splitDim (rows M t) P
  have d := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker P) h)
  rw [← projectRows M b t, ← projectRows M b s, Matrix.rank_eq_finrank_span_row,
    Matrix.rank_eq_finrank_span_row]
  change finrank ℂ (rows M s) + finrank ℂ ((rows M t).map P) ≤
    finrank ℂ (rows M t) + finrank ℂ ((rows M s).map P)
  omega

omit [Fintype I] [Fintype J] [Fintype H] in
private theorem nested (M : Matrix I I ℂ) (b : J → I) (s : H → J) :
    rows M (b ∘ s) ≤ rows M b :=
  span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨s i,rfl⟩)

/-- Every independent separator row invisible inside the bag costs two
ambient dimensions beyond the principal rank. Selectors may repeat. -/
theorem separatorRank {M : Matrix I I ℂ} (h : M.IsSymm) (b : J → I) (s : H → J) :
    (M.submatrix b b).rank + 2 * (M.submatrix (b ∘ s) id).rank ≤
      M.rank + 2 * (M.submatrix (b ∘ s) b).rank := by
  have c := loss M b (b ∘ s) b (nested M b s)
  have eq : M.submatrix id b = (M.submatrix b id).transpose :=
    Matrix.ext fun i j => (h.apply i (b j)).symm
  have d := loss M b (b ∘ s) id (nested M id (b ∘ s))
  rw [eq, Matrix.rank_transpose, Matrix.submatrix_id_id] at d
  omega

/-- Bound a shared program using only observed entries inside the bag
and on the separator rows across the entire family. -/
theorem separatorBudget {n k : ℕ} {E : Fin n → Fin n → Prop}
    {A : Matrix (Fin n) (Fin n) ℂ} (h : Scalar (direction E) (values E A) k)
    (b : J → Fin n) (s : H → J) (localData : ∀ i j, E (b i) (b j))
    (across : ∀ i j, E (b (s i)) j) :
    (A.submatrix b b).rank + 2 * (A.submatrix (b ∘ s) id).rank ≤
      2*k + 2 * (A.submatrix (b ∘ s) b).rank := by
  obtain ⟨M,sym,_,e,r⟩ := (completion E A).mp h
  have a : M.submatrix b b = A.submatrix b b :=
    Matrix.ext fun i j => e _ _ (localData i j)
  have c : M.submatrix (b ∘ s) id = A.submatrix (b ∘ s) id :=
    Matrix.ext fun i j => e _ _ (across i j)
  have d : M.submatrix (b ∘ s) b = A.submatrix (b ∘ s) b :=
    Matrix.ext fun i j => e _ _ (across i (b j))
  have bound := separatorRank sym b s
  rw [a,c,d] at bound
  exact bound.trans (Nat.add_le_add_right r _)

end Incidence.Radial
