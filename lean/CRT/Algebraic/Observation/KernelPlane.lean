module

public import CRT.Algebraic.Observation.PureCaps

/-!
# One kernel plane for two ports

`frameCriterion` replaces the polar rank constraint by equations on
one common plane. `purchase` tests independent restrictions on the two
pure responses, including rectangular mixed data and arbitrary degrees
inside a program. Frames need no metric, only independent columns.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Kernel
open Module Matrix ProductWitnessTangent ProjectiveProductPrograms Radial MvPolynomial
variable {m n d k : ℕ}

/-- A rectangular array in algebraic coordinates. -/
abbrev Rect (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ

/-- Stack two lists of column components to give a single frame candidate. -/
def stack (X : Rect m d) (Y : Rect n d) : Matrix (Fin m ⊕ Fin n) (Fin d) ℂ :=
  of (Sum.elim X Y)

/-- The required width is a truncated difference, so the empty frame
correctly handles a budget already covering the entire polar matrix. -/
abbrev width (m n k : ℕ) := m+n-2*k

/-- Split the equation on a frame into two independent extension problems. -/
theorem split (A : Sq m) (B : Rect m n) (D : Sq n) (X : Rect m d) (Y : Rect n d) :
    fromBlocks A B B.transpose D * stack X Y = 0 ↔
      A * X = -(B * Y) ∧ D * Y = -(B.transpose * X) := by
  have eq : fromBlocks A B B.transpose D * stack X Y =
      stack (A * X + B * Y) (D * Y + B.transpose * X) := by
    have l {U : Rect m d} {V : Rect n d} (i : Fin m) (j : Fin d) :
        stack U V (.inl i) j = U i j := rfl
    have r {U : Rect m d} {V : Rect n d} (i : Fin n) (j : Fin d) :
        stack U V (.inr i) j = V i j := rfl
    apply Matrix.ext
    rintro (i | i) j <;> simp [Matrix.mul_apply,Fintype.sum_sum_type,l,r,add_comm]
  rw [eq]
  constructor
  · intro h
    exact ⟨eq_neg_of_add_eq_zero_left (Matrix.ext fun i j => congrArg
      (fun M => M (Sum.inl i) j) h),eq_neg_of_add_eq_zero_left (Matrix.ext fun i j => congrArg
      (fun M => M (Sum.inr i) j) h)⟩
  · rintro ⟨a,b⟩
    rw [a,b,neg_add_cancel,neg_add_cancel]
    apply Matrix.ext
    rintro (i | i) j <;> rfl

/-- Every eligible completion supplies a frame, and independent columns
in the common kernel force the sharp rank bound. -/
theorem frameCriterion (A : Sq m) (B : Rect m n) (D : Sq n) :
    (fromBlocks A B B.transpose D).rank ≤ 2*k ↔
      ∃ (X : Rect m (width m n k)) (Y : Rect n (width m n k)),
      Function.Injective (stack X Y).mulVec ∧ A * X = -(B * Y) ∧ D * Y = -(B.transpose * X) := by
  let M := fromBlocks A B B.transpose D
  let K := LinearMap.ker M.mulVecLin
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + finrank ℂ K = _ at h
  simp only [Module.finrank_pi,Fintype.card_sum,Fintype.card_fin] at h
  change M.rank ≤ 2*k ↔ _
  constructor
  · intro hr
    have l : finrank ℂ (Fin (width m n k) → ℂ) ≤ finrank ℂ K := by
      rw [Module.finrank_pi,Fintype.card_fin]
      unfold width
      omega
    obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp l
    let W := LinearMap.toMatrix' (K.subtype.comp f)
    let X := W.submatrix Sum.inl id
    let Y := W.submatrix Sum.inr id
    have w : stack X Y = W := by
      apply Matrix.ext
      rintro (i | i) j <;> rfl
    refine ⟨X,Y,?_,(split A B D X Y).mp ?_⟩
    · rw [w]
      intro a b e
      simp only [W,LinearMap.toMatrix'_mulVec,LinearMap.comp_apply] at e
      exact hf (Subtype.ext e)
    · rw [w]
      apply Matrix.mulVec_injective
      funext x
      rw [← mulVec_mulVec,zero_mulVec]
      unfold W
      rw [LinearMap.toMatrix'_mulVec]
      exact (f x).property
  · rintro ⟨X,Y,i,a,b⟩
    let W := stack X Y
    have e : M * W = 0 := (split A B D X Y).mpr ⟨a,b⟩
    have inK (v) : W.mulVecLin v ∈ K := by
      change M *ᵥ W *ᵥ v = 0
      rw [mulVec_mulVec,e,zero_mulVec]
    let g := W.mulVecLin.codRestrict K inK
    have inj : Function.Injective g := fun _ _ eq => i (congrArg Subtype.val eq)
    have l := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_pi,Fintype.card_fin] at l
    unfold width at l
    omega

/-- Rectangular two-port polarization in sum coordinates. -/
def table (m n : ℕ) (p : TupleProgram (m+n) k Unit) :=
  (quadraticPolarization (p.output ())).submatrix
    (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m+n)) finSumFinEquiv

/-- Rectangular polar feasibility. Higher-degree instructions are allowed
on the program side of the equivalence. -/
theorem rectangular (A : Sq m) (B : Rect m n) (D : Sq n) :
    (∃ p : TupleProgram (m+n) k Unit, table m n p = fromBlocks A B B.transpose D) ↔
    A.IsSymm ∧ D.IsSymm ∧ (fromBlocks A B B.transpose D).rank ≤ 2*k := by
  constructor
  · rintro ⟨p,h⟩
    have a : (table m n p).IsSymm := Matrix.ext fun i j =>
      (polarization_isSymm (homogeneousComponent 2 (p.output ()))).apply _ _
    rw [h] at a
    refine ⟨Matrix.ext fun i j => a.apply (.inl i) (.inl j),
      Matrix.ext fun i j => a.apply (.inr i) (.inr j),?_⟩
    rw [← h]
    exact (rank_submatrix_le _ _ _).trans (quadraticPolarization_rank_le p ())
  · rintro ⟨a,d,r⟩
    let e : Fin m ⊕ Fin n ≃ Fin (m+n) := finSumFinEquiv
    let N := fromBlocks A B B.transpose D
    let M := reindex e e N
    have s : N.IsSymm := by
      apply Matrix.ext
      rintro (i|i) (j|j)
      · exact a.apply i j
      · rfl
      · rfl
      exact d.apply i j
    have u : M.IsSymm := Matrix.ext fun i j => s.apply (e.symm i) (e.symm j)
    have h := matrixHom M
    obtain ⟨p,hp⟩ := (quadratic_exact_iff_rank (t := k) h.totalDegree_le).mpr (by
      rw [quadraticPolarization,homogeneousComponent_eq_self h,polar_matrix M u]
      exact (rank_reindex e e _).le.trans r)
    refine ⟨p,?_⟩
    rw [table,hp,quadraticPolarization,homogeneousComponent_eq_self h,polar_matrix M u]
    ext i j
    change N (e.symm (e i)) (e.symm (e j)) = _
    simp [N]

/-- Fix a common plane before applying the independent pure-port tests
P and Q. For example, use two closed norm balls in these coordinates. -/
theorem purchase (k : ℕ) (B : Rect m n) (P : Sq m → Prop) (Q : Sq n → Prop) :
    (∃ (p : TupleProgram (m+n) k Unit) (A : Sq m) (D : Sq n),
      table m n p = fromBlocks A B B.transpose D ∧ P A ∧ Q D) ↔
    ∃ (X : Rect m (width m n k)) (Y : Rect n (width m n k)),
      Function.Injective (stack X Y).mulVec ∧
      (∃ A : Sq m, A.IsSymm ∧ A * X = -(B * Y) ∧ P A) ∧
      (∃ D : Sq n, D.IsSymm ∧ D * Y = -(B.transpose * X) ∧ Q D) := by
  constructor
  · rintro ⟨p,A,D,e,a,d⟩
    obtain ⟨s,t,h⟩ := (rectangular A B D).mp ⟨p,e⟩
    obtain ⟨X,Y,i,x,y⟩ := (frameCriterion A B D).mp h
    exact ⟨X,Y,i,⟨A,s,x,a⟩,⟨D,t,y,d⟩⟩
  · rintro ⟨X,Y,i,⟨A,s,x,a⟩,⟨D,t,y,d⟩⟩
    obtain ⟨p,e⟩ := (rectangular (k := k) A B D).mpr
      ⟨s,t,(frameCriterion A B D).mpr ⟨X,Y,i,x,y⟩⟩
    exact ⟨p,A,D,e,a,d⟩

end Incidence.Pure.Kernel
