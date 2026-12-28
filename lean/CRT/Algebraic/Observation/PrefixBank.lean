module

public import CRT.Algebraic.Observation.CyclicTable

/-!
# Prefix observations of a product bank

The table includes responses to forbidden pairs, even when those pairs
are never tested. Only the hub block is fixed in the lower bound.
-/

@[expose] public section
noncomputable section
namespace Incidence.Triangular
open ProductWitnessTangent ProjectiveProductPrograms Radial MvPolynomial
variable {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}

/-- The entire mixed block extracted from an arbitrary register program. -/
def table (n : ℕ) (p : TupleProgram (n+n) k Unit) :=
  (quadraticPolarization (p.output ())).submatrix (Fin.castAdd n) (Fin.natAdd n)

/-- Exact zero quadratic block on the common inputs. -/
def Null (n : ℕ) (p : TupleProgram (n+n) k Unit) :=
  (quadraticPolarization (p.output ())).submatrix (Fin.castAdd n) (Fin.castAdd n) = 0

/-- Higher-degree terms and unconstrained private pairings cannot beat rank. -/
theorem tableRank (p : TupleProgram (n+n) k Unit) (a : Null n p) :
    (table n p).rank ≤ k := by
  let A := quadraticPolarization (p.output ())
  have s : A.IsSymm := polarization_isSymm _
  have b := separatorRank s (Fin.castAdd n) id
  unfold Null at a
  change A.submatrix _ _ = 0 at a
  rw [Function.comp_id,a,Matrix.rank_zero] at b
  have r : A.rank ≤ 2*k := quadraticPolarization_rank_le p ()
  have l := (A.submatrix (Fin.castAdd n) id).rank_submatrix_le id (Fin.natAdd n)
  change (table n p).rank ≤ (A.submatrix (Fin.castAdd n) id).rank at l
  omega

/-- A genuine program with homogeneous output and zero private block.
No limit or numerical approximation is used to realize a chosen table. -/
theorem implement (r : M.rank ≤ k) :
    ∃ p : TupleProgram (n+n) k Unit, Null n p ∧ table n p = M ∧
      (p.output ()).IsHomogeneous 2 ∧
      (quadraticPolarization (p.output ())).submatrix (Fin.natAdd n) (Fin.natAdd n) = 0 := by
  let L : Matrix (Fin (n+n)) (Fin n) ℂ :=
    Matrix.of fun i j => if i = Fin.castAdd n j then 1 else 0
  let R : Matrix (Fin n) (Fin (n+n)) ℂ :=
    Matrix.of fun i j => if j = Fin.natAdd n i then 1 else 0
  let D := L * M * R
  let A := D + D.transpose
  have s : A.IsSymm := Matrix.ext fun i j => add_comm (D j i) (D i j)
  have a : D.rank ≤ k := (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans r)
  have u := (doubleRank D).trans (Nat.mul_le_mul_left 2 a)
  have h := matrixHom A
  obtain ⟨p,hp⟩ := (quadratic_exact_iff_rank (t := k) h.totalDegree_le).mpr (by
    rw [quadraticPolarization,homogeneousComponent_eq_self h,polar_matrix A s]
    exact u)
  have e : quadraticPolarization (p.output ()) = A := by
    rw [hp,quadraticPolarization,homogeneousComponent_eq_self h,polar_matrix A s]
  have ne (i j : Fin n) : Fin.natAdd n i ≠ Fin.castAdd n j := by
    intro b
    have v := congrArg Fin.val b
    simp at v
    omega
  refine ⟨p,?_,?_,hp.symm ▸ h,?_⟩
  all_goals
    simp only [Null,table,e]
    ext i j
    simp only [A,D,L,R,Matrix.mul_apply,Matrix.of_apply,Matrix.add_apply,
      Matrix.transpose_apply,Matrix.submatrix_apply,ne,Ne.symm (ne _ _)]
    simp [Fin.ext_iff]
  simp [← Fin.ext_iff]

/-- Exact normalized prefix observations cost n products. -/
theorem prefixPrice (n k : ℕ) :
    (∃ p : TupleProgram (n+n) k Unit, Null n p ∧ ∃ H, Control (table n p) 0 H) ↔ n ≤ k := by
  constructor
  · rintro ⟨p,z,H,a⟩
    exact (exactRank a) ▸ tableRank p z
  intro le
  obtain ⟨p,z,e,_⟩ := implement (M := (1 : Matrix (Fin n) (Fin n) ℂ)) (k := k)
    (by simpa using le)
  refine ⟨p,z,0,?_⟩
  rw [e]
  exact ⟨fun i => Matrix.one_apply_eq i,fun i j h => by simp [h.ne],
    fun i j h => by simp [h.ne']⟩

/-- Every eligible bank obeys the powered lower certificate. -/
theorem reject {ε H : ℝ} (p : TupleProgram (n+n) k Unit) (z : Null n p)
    (h : Control (table n p) ε H) (kn : k ≤ n) (l : 0 ≤ ε) (u : ε ≤ 1) :
    1 ≤ cost n * max 1 H ^ k * ε ^ (n-k) :=
  obstruction h (tableRank p z) kn l u

/-- Matching program family with a single constant for all scales. -/
theorem build (q : k ≤ n) (h : 0 < k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ p : TupleProgram (n+n) k Unit, Null n p ∧
        Control (table n p) (C*t^k) (C/t^(n-k)) := by
  obtain ⟨C,c,b⟩ := constants n k
  refine ⟨C,c,fun t l u => ?_⟩
  obtain ⟨p,z,e,_⟩ := implement (cyclicRank n h t)
  exact ⟨p,z,e.symm ▸ cyclicBound q l u (zero_le_one.trans c) b⟩

/-- Sharp one-product decision at every positive tolerance up to one. -/
theorem onePrice (hn : 1 < n) {ε H : ℝ} (p : 0 < ε) (u : ε ≤ 1) :
    (∃ f : TupleProgram (n+n) 1 Unit, Null n f ∧ Control (table n f) ε H) ↔
      1 ≤ ε^(n-1)*H := by
  constructor
  · rintro ⟨f,z,a⟩
    exact corner a (tableRank f z) hn p.le
  intro h
  obtain ⟨f,z,e,_⟩ := implement (cyclicRank n (show 0 < 1 by decide) ε)
  have a := geometric n hn.le p u
  refine ⟨f,z,?_⟩
  rw [e]
  exact ⟨a.diag,a.upper,fun i j b => (a.lower i j b).trans
    ((div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm]))⟩

end Incidence.Triangular
