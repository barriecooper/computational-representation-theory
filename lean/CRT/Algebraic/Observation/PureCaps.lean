module

public import CRT.Algebraic.Observation.SoftHub

/-!
# Redistributing pure responses

Use a sum index for the two groups of inputs. The polar convention
charges two ranks per product. The theorem bank bridges this block
description to arbitrary register programs, and move changes caps.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure
open ProductWitnessTangent ProjectiveProductPrograms Radial MvPolynomial Matrix
variable {n k : ℕ}

/-- Square table on one group of wires. -/
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Full polar form with a prescribed mixed table. -/
def block (A B D : Sq n) := fromBlocks A B B.transpose D

/-- Both diagonal blocks are symmetric and the assembled rank fits. -/
def Fits (A B D : Sq n) (k : ℕ) :=
  A.IsSymm ∧ D.IsSymm ∧ (block A B D).rank ≤ 2*k

/-- The actual second-order table with input groups separated. -/
def polar (n : ℕ) (p : TupleProgram (n+n) k Unit) :=
  (quadraticPolarization (p.output ())).submatrix
    (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n+n)) finSumFinEquiv

/-- A witness with arbitrary intermediate degrees always gives a fitting form. -/
theorem ofProgram {A B D : Sq n} {p : TupleProgram (n+n) k Unit}
    (h : polar n p = block A B D) : Fits A B D k := by
  have a : (polar n p).IsSymm := Matrix.ext fun i j =>
    (polarization_isSymm (homogeneousComponent 2 (p.output ()))).apply _ _
  rw [h] at a
  refine ⟨Matrix.ext fun i j => a.apply (.inl i) (.inl j),
    Matrix.ext fun i j => a.apply (.inr i) (.inr j),?_⟩
  rw [← h]
  exact (rank_submatrix_le _ _ _).trans (quadraticPolarization_rank_le p ())

/-- Feasibility gives an actual homogeneous output, including for singular blocks. -/
theorem bank (A B D : Sq n) :
    Fits A B D k ↔ ∃ p : TupleProgram (n+n) k Unit,
      polar n p = block A B D ∧ (p.output ()).IsHomogeneous 2 := by
  refine ⟨?_,fun ⟨_,e,_⟩ => ofProgram e⟩
  rintro ⟨a,d,r⟩
  let e : Fin n ⊕ Fin n ≃ Fin (n+n) := finSumFinEquiv
  let M := reindex e e (block A B D)
  have s : (block A B D).IsSymm := by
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
  refine ⟨p,?_,hp.symm ▸ h⟩
  rw [polar,hp,quadraticPolarization,homogeneousComponent_eq_self h,polar_matrix M u]
  ext i j
  change block A B D (e.symm (e i)) (e.symm (e j)) = _
  simp

/-- Absolute entry limits in the given wire coordinates. -/
def Cap (A : Sq n) (b : ℝ) := ∀ i j, ‖A i j‖ ≤ b

/-- Entrywise feasibility with independent limits. -/
def Buys (B : Sq n) (k : ℕ) (δ P : ℝ) :=
  ∃ A D, Fits A B D k ∧ Cap A δ ∧ Cap D P

/-- Congruence changes the two pure blocks reciprocally while retaining B. -/
theorem scale {A B D : Sq n} (h : Fits A B D k) (t : ℂ) (p : t ≠ 0) :
    Fits ((t^2) • A) B ((t⁻¹^2) • D) k := by
  let w : Fin n ⊕ Fin n → ℂ := Sum.elim (fun _ => t) (fun _ => t⁻¹)
  have e : block ((t^2) • A) B ((t⁻¹^2) • D) =
      diagonal w * block A B D * diagonal w := by
    apply Matrix.ext
    rintro (i|i) (j|j) <;>
      simp [diagonal_mul,mul_diagonal,w,block] <;> field_simp
  refine ⟨Matrix.ext fun i j => congrArg (fun a : ℂ => t^2 * a) (h.1.apply i j),
    Matrix.ext fun i j => congrArg (fun a : ℂ => t⁻¹^2 * a) (h.2.1.apply i j),?_⟩
  rw [e]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans h.2.2)

/-- The product of positive caps orders the feasible sets. -/
theorem move {B : Sq n} {δ P δ' P' : ℝ} (a : 0 < δ) (b : 0 < δ')
    (e : δ*P ≤ δ'*P') (h : Buys B k δ P) : Buys B k δ' P' := by
  obtain ⟨A,D,f,c,d⟩ := h
  let t := Real.sqrt (δ'/δ)
  have u : 0 < t := Real.sqrt_pos.mpr (div_pos b a)
  have v : ‖(t : ℂ)‖^2 = δ'/δ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos u]
    exact Real.sq_sqrt (div_pos b a).le
  refine ⟨_,_,scale f t (by exact_mod_cast u.ne'),?_,?_⟩
  · intro i j
    rw [Matrix.smul_apply,smul_eq_mul,norm_mul,norm_pow,v]
    exact (mul_le_mul_of_nonneg_left (c i j) (div_pos b a).le).trans (div_mul_cancel₀ _ a.ne').le
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul,norm_pow,norm_inv,inv_pow,v,inv_mul_le_iff₀ (div_pos b a)]
  apply (d i j).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ a,mul_comm P]
  exact e

/-- Equal cap products give identical purchase decisions. -/
theorem invariant {B : Sq n} {δ P δ' P' : ℝ} (a : 0 < δ) (b : 0 < δ')
    (e : δ*P = δ'*P') : Buys B k δ P ↔ Buys B k δ' P' :=
  ⟨move a b e.le,move b a e.ge⟩

/-- An ordinary rank-k factorization buys both zero blocks. -/
theorem free {B : Sq n} (r : B.rank ≤ k) : Fits 0 B 0 k := by
  obtain ⟨p,z,e,_,d⟩ := Triangular.implement r
  apply ofProgram (p := p)
  have s : (polar n p).IsSymm := Matrix.ext fun i j =>
    (polarization_isSymm (homogeneousComponent 2 (p.output ()))).apply _ _
  apply Matrix.ext
  rintro (i|i) (j|j)
  · exact congrArg (fun A : Sq n => A i j) z
  · exact congrArg (fun A : Sq n => A i j) e
  · exact (s.apply (.inl j) (.inr i)).trans (congrArg (fun A : Sq n => A j i) e)
  exact congrArg (fun A : Sq n => A i j) d

/-- A zero first cap forces the original rank criterion. -/
theorem zeroCap {B : Sq n} {P : ℝ} (p : 0 ≤ P) :
    Buys B k 0 P ↔ B.rank ≤ k := by
  constructor
  · rintro ⟨A,D,h,c,_⟩
    obtain ⟨f,e,_⟩ := (bank A B D).mp h
    have z : Triangular.Null n f := Matrix.ext fun i j =>
      (congrArg (fun M => M (Sum.inl i) (Sum.inl j)) e).trans (norm_le_zero_iff.mp (c i j))
    have b : Triangular.table n f = B := Matrix.ext fun i j =>
      congrArg (fun M => M (Sum.inl i) (Sum.inr j)) e
    rw [← b]
    exact Triangular.tableRank f z
  exact fun r => ⟨0,0,free r,fun _ _ => by simp,fun _ _ => by simpa using p⟩

/-- The guarded exponent survives independent caps whose product fits
the prefix error times the reverse cap. -/
theorem guard {B : Sq n} {ε H δ P : ℝ} (h : Buys B k δ P)
    (a : Triangular.Control B ε H) (q : k ≤ n)
    (l : 0 < ε) (u : ε ≤ 1) (v : 1 ≤ H) (z : 0 < δ) (c : δ*P ≤ ε*H) :
    1 ≤ Triangular.cost (n+n) * H^(2*k) * ε^(2*(n-k)) := by
  obtain ⟨A,D,f,g,b⟩ := move z l c h
  obtain ⟨p,e,_⟩ := (bank A B D).mp f
  have t : Triangular.table n p = B := Matrix.ext fun i j =>
    congrArg (fun M => M (Sum.inl i) (Sum.inr j)) e
  apply Triangular.guarded p q l.le u v (t.symm ▸ a)
  · intro i j
    change ‖polar n p (.inl i) (.inl j)‖ ≤ ε
    rw [e]
    exact g i j
  intro i j
  change ‖polar n p (.inr i) (.inr j)‖ ≤ H
  rw [e]
  exact b i j

end Incidence.Pure
