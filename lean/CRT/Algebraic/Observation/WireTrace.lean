module

public import CRT.Algebraic.Observation.BandTrace
public import CRT.Algebraic.Observation.PolarCut

/-!
# Equal gain totals on the two monitor graphs

The centered trace vanishes for every identity-wired bank. The
cancellation uses the ordinary symmetry of both pure blocks even when
their entries are complex. `wireBalance` converts it to a metric test.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Monitor
open Matrix Module
variable {n l k : ℕ} {A D J : Sq n} {a b τ r ε : ℝ}
open scoped InnerProductSpace

/-- The two ports with the Hilbert norm, for taking spectral bands. -/
abbrev Wires (n : ℕ) := EuclideanSpace ℂ (Fin n ⊕ Fin n)

/-- The cheap readout, with a zero second row for matrix arithmetic. -/
def pick (J : Sq n) : Table n := fromBlocks J 1 0 0

private theorem skew {C S : Sq n} (e : C.transpose = -C) (s : S.IsSymm) :
    trace (C*S) = 0 := by
  have h : trace (C*S) = -trace (C*S) := by
    calc
      _ = trace ((C*S).transpose) := (trace_transpose _).symm
      _ = _ := by rw [transpose_mul,s.eq,e,mul_neg,trace_neg,trace_mul_comm]
  linear_combination (1/2 : ℂ)*h

private theorem diagonal (W X Y Z : Sq n) :
    trace (fromBlocks W X Y Z) = trace W + trace Z := by
  simp [trace,diag,Fintype.sum_sum_type]

private theorem read (M : Table n) :
    LinearMap.trace ℂ (Wires n) M.toEuclideanLin = trace M := by
  rw [toEuclideanLin_eq_toLin_orthonormal,LinearMap.trace_eq_matrix_trace ℂ
    (EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℂ).toBasis,LinearMap.toMatrix_toLin]

private theorem gram (M : Table n) :
    M.toEuclideanLin.adjoint.comp M.toEuclideanLin = (Mᴴ * M).toEuclideanLin := by
  rw [← toEuclideanLin_conjTranspose_eq_adjoint]
  exact (toLpLin_mul_same 2 Mᴴ M).symm

private theorem price (t : Rotation J) (realJ : Jᴴ = J.transpose) :
    (pick J)ᴴ * pick J - 1 = fromBlocks 0 (-J) J 0 := by
  rw [pick,fromBlocks_conjTranspose,fromBlocks_multiply,realJ,orthogonal t,t.skew]
  simp only [conjTranspose_one,conjTranspose_zero,zero_mul,mul_one,one_mul,add_zero]
  rw [sub_eq_iff_eq_add]
  exact (by simpa [fromBlocks_one] using
    (fromBlocks_add (0 : Sq n) (-J) J 0 1 0 0 1).symm)

private theorem sym (e : A.IsSymm) : Aᴴ.IsSymm := by
  rw [IsSymm,← conjTranspose_transpose_eq_transpose_conjTranspose,e.eq]

/-- Centering at any squared cutoff preserves the balance. -/
theorem wireBalance (t : Rotation J) (realJ : Jᴴ = J.transpose)
    (sa : A.IsSymm) (sd : D.IsSymm) (r : ℝ) :
    let F := (block A 1 D).toEuclideanLin
    let B := (pick J).toEuclideanLin
    LinearMap.trace ℂ (Wires n) ((B.adjoint.comp B - LinearMap.id).comp
      (F.adjoint.comp F - (r:ℂ) • LinearMap.id)) = 0 := by
  dsimp only
  rw [gram,gram,← show (1 : Table n).toEuclideanLin = LinearMap.id from toLpLin_one 2,
    ← map_smul,← map_sub,← map_sub,price t realJ]
  rw [← show ∀ X Y : Table n, (X*Y).toEuclideanLin = X.toEuclideanLin.comp Y.toEuclideanLin
    from fun X Y => toLpLin_mul_same 2 X Y,read,mul_sub,Matrix.mul_smul,mul_one,trace_sub,
    trace_smul,diagonal,trace_zero,zero_add,smul_zero,sub_zero]
  rw [block,fromBlocks_conjTranspose,fromBlocks_multiply,fromBlocks_multiply,diagonal]
  simp only [transpose_one,conjTranspose_one,zero_mul,mul_one,one_mul,zero_add,add_zero,
    mul_add,neg_mul,trace_neg,trace_add,skew t.skew sa,skew t.skew sd,skew t.skew (sym sa),
    skew t.skew (sym sd),neg_zero]

end Incidence.Pure.Monitor
