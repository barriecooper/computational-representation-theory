module

public import CRT.Algebraic.Deformation.Lifting.ForkMinimum

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix Module ProductWitnessTangent ProjectiveProductPrograms Filter Topology
noncomputable section

variable {n k t d : ℕ}

namespace ForkEight

theorem flattenings :
    (show Matrix (Fin 4) (Fin 8 × Fin 8) ℂ from
      fun a ij => slices a ij.1 ij.2).rank = 4 ∧
    (show Matrix (Fin 8) (Fin 4 × Fin 8) ℂ from
      fun i aj => slices aj.1 i aj.2).rank = 8 ∧
    (show Matrix (Fin 8) (Fin 4 × Fin 8) ℂ from
      fun j ai => slices ai.1 ai.2 j).rank = 8 := by
  let O : Matrix (Fin 4) (Fin 8 × Fin 8) ℂ := fun a ij => slices a ij.1 ij.2
  let L : Matrix (Fin 8) (Fin 4 × Fin 8) ℂ := fun i aj => slices aj.1 i aj.2
  let R : Matrix (Fin 8) (Fin 4 × Fin 8) ℂ := fun j ai => slices ai.1 ai.2 j
  let c : Fin 4 → Fin 8 × Fin 8 := ![(0,0),(4,4),(0,2),(0,3)]
  have ho : O.submatrix id c = 1 := by
    have he : O.submatrix id c = (columns read (slice slices)).transpose := by
      ext i j
      fin_cases j <;> rfl
    rw [he,pivots,transpose_one]
  let D : Matrix (Fin 4 × Fin 8) (Fin 8) ℂ := fun a j => if a.2 = j then base a.1 else 0
  have h (i j) : ∑ a, slices a i j * base a = (1 : Sq 8) i j := by
    simpa [mixedContraction,mul_comm] using congrArg (fun M : Sq 8 => M i j) normalized
  have hl : L * D = 1 := by
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simpa [L,D,mul_ite] using h i j
  have hr : R * D = 1 := by
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simpa [R,D,mul_ite,Matrix.one_apply,eq_comm] using h j i
  refine ⟨le_antisymm (by simpa using rank_le_card_height O) ?_,
    le_antisymm (by simpa using rank_le_card_height L) ?_,
    le_antisymm (by simpa using rank_le_card_height R) ?_⟩
  · simpa [ho] using rank_submatrix_le O id c
  · simpa [hl] using rank_mul_le_left L D
  · simpa [hr] using rank_mul_le_left R D

open MvPolynomial
abbrev Poly := MvPolynomial (Fin 4) ℂ
abbrev Mat := Matrix (Fin 4) (Fin 4) Poly

def N : Mat := single 0 2 (X 2) + single 0 3 (X 3)
def H : Poly := X 0 ^ 2 * X 1 ^ 2

def polynomialBlock (A B : Mat) : Matrix (Fin 8) (Fin 8) Poly :=
  (fromBlocks A 0 0 B).submatrix (@finSumFinEquiv 4 4).symm (@finSumFinEquiv 4 4).symm

def pencil := polynomialBlock ((X 0 : Poly) • (1 : Mat) + N) ((X 1 : Poly) • 1)

theorem specialization (a : Fin 4 → ℂ) :
    (eval a).mapMatrix pencil = mixedContraction slices a := by
  rw [contraction,Fork.contraction]
  have he : (eval a).mapMatrix ((X 0 : Poly) • (1 : Mat) + N) =
      a 0 • (1 : Sq 4) + a 2 • Fork.X + a 3 • Fork.Y := by
    ext i j
    change eval a _ = _
    simp [N,Fork.X,Fork.Y,single,Matrix.one_apply,apply_ite (eval a),add_assoc]
  have hf : (eval a).mapMatrix ((X 1 : Poly) • (1 : Mat)) = a 1 • (1 : Sq 4) := by
    ext i j
    change eval a _ = _
    simp [Matrix.one_apply,apply_ite (eval a)]
  change _ = block (a 0 • (1 : Sq 4) + a 2 • Fork.X + a 3 • Fork.Y) _
  rw [← he,← hf]
  ext i j
  unfold pencil polynomialBlock block
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,submatrix_apply]
  cases (@finSumFinEquiv 4 4).symm i <;> cases (@finSumFinEquiv 4 4).symm j <;> simp

theorem square : pencil.det = H^2 := by
  unfold pencil polynomialBlock
  rw [det_submatrix_equiv_self,det_fromBlocks_zero₂₁,det_smul,det_one,mul_one,
    det_of_isUpperTriangular]
  · have h (i) : ((X 0 : Poly) • (1 : Mat) + N) i i = X 0 := by
      fin_cases i <;> simp [N,single]
    simp [h,H]
    ring
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [N,single]

theorem common_divisor (i j : Fin 8) : H ∣ pencil.adjugate i j := by
  let x : Poly := X 0
  let y : Poly := X 1
  let Q := polynomialBlock (y^2 • (x • (1 : Mat) - N)) ((x^2*y) • 1)
  have hn : N * N = 0 := by ext; simp [N,single,Matrix.mul_apply,Fin.sum_univ_succ]
  have he : pencil * Q = H • (1 : Matrix (Fin 8) (Fin 8) Poly) := by
    have h : 1 = polynomialBlock 1 1 := by
      unfold polynomialBlock
      rw [fromBlocks_one,submatrix_one_equiv]
    rw [h]
    unfold pencil Q polynomialBlock
    rw [submatrix_mul_equiv,fromBlocks_multiply]
    have ha : (x • (1 : Mat) + N) * (y^2 • (x • (1 : Mat) - N)) = H • (1 : Mat) := by
      rw [Matrix.mul_smul,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.smul_mul,
        Matrix.one_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,hn,
        sub_zero,sub_add_cancel,smul_smul,smul_smul]
      unfold H x y
      congr 1
      ring
    have hb : (y • (1 : Mat)) * ((x^2*y) • (1 : Mat)) = H • (1 : Mat) := by
      rw [Matrix.smul_mul,Matrix.one_mul,smul_smul,show y*(x^2*y) = H by change _ = x^2*y^2; ring]
    simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
    change (fromBlocks ((x • (1 : Mat) + N) * _) 0 0 ((y • (1 : Mat)) * _)).submatrix _ _ = _
    rw [ha,hb]
    ext u v
    simp only [submatrix_apply,Matrix.smul_apply]
    cases (@finSumFinEquiv 4 4).symm u <;> cases (@finSumFinEquiv 4 4).symm v <;> simp
  have hm := congrArg (fun A => pencil.adjugate * A) he
  rw [← Matrix.mul_assoc,adjugate_mul,square,Matrix.smul_mul,one_mul,
    Matrix.mul_smul,mul_one,pow_two,mul_smul] at hm
  have hh : H ≠ 0 := mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ (X_ne_zero _))
  exact ⟨Q i j,mul_left_cancel₀ hh (congrArg (fun A => A i j) hm.symm)⟩

end ForkEight

end
end Incidence.BilinearTensor
