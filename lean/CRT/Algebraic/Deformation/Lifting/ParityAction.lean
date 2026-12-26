module

public import CRT.Algebraic.Deformation.Lifting.ParityCubics
public import CRT.Algebraic.Deformation.Lifting.RadicalAction

/-!
# A family of primary actions with two check columns

The off-diagonal block has two pivot rows for the exceptional variable.
The remaining rows consist of columns on the moment curve, each scaled
by its encoded linear form.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Parity
open Matrix Module
variable {t : ℕ}

/-- Index in the first copy. -/
def left (i : Fin t) := (@finSumFinEquiv t t) (Sum.inl i)
/-- Index in the second copy. -/
def right (i : Fin t) := (@finSumFinEquiv t t) (Sum.inr i)

/-- Embed a square into the upper right corner. -/
def upper : Sq t →ₗ[ℂ] Sq (t+t) where
  toFun M := (fromBlocks (0 : Sq t) M 0 (0 : Sq t)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm
  map_add' M N := by
    have h : fromBlocks (0 : Sq t) (M+N) 0 (0 : Sq t) =
        fromBlocks 0 M 0 0 + fromBlocks 0 N 0 0 := by simp [fromBlocks_add]
    rw [h]; rfl
  map_smul' c M := by
    have h : fromBlocks (0 : Sq t) (c • M) 0 (0 : Sq t) =
        c • fromBlocks 0 M 0 0 := by simp [fromBlocks_smul]
    rw [h]; rfl

namespace Checks
variable (b : Checks t)

/-- Pivot rows, followed by a scaled Vandermonde array. -/
def array : (Fin t → ℂ) →ₗ[ℂ] Sq t where
  toFun u := Matrix.of fun i j =>
    if i = b.o ∨ i = b.a then if i = j then u b.a else 0
    else w j ^ (i.val - 2) * b.encode u j
  map_add' u v := by ext i j; simp [mul_add]; split_ifs <;> simp
  map_smul' c u := by ext i j; simp [mul_left_comm]

/-- The scalar acts on both copies. Products of radical parts vanish. -/
def action : RadicalAction t (t+t) b.o where
  N := upper.comp b.array
  unit := by
    have h : b.array (Pi.single b.o 1) = 0 := by
      ext i j
      simp [array,b.unit,b.ne.symm]
    rw [LinearMap.comp_apply,h,map_zero]
  zero u v := by simp [upper,submatrix_mul_equiv,fromBlocks_multiply]

/-- Entries in the diagonal block. -/
theorem diag (u) (i j : Fin t) :
    b.action.act u (left i) (left j) = if i = j then u b.o else 0 := by
  simp [RadicalAction.formula,action,upper,left,Matrix.one_apply]

/-- Entries in the off-diagonal block. -/
theorem off (u) (i j : Fin t) :
    b.action.act u (left i) (right j) =
      if i = b.o ∨ i = b.a then if i = j then u b.a else 0
      else w j ^ (i.val - 2) * b.encode u j := by
  have ne : left i ≠ right j := fun e => Sum.inl_ne_inr (finSumFinEquiv.injective e)
  rw [RadicalAction.formula,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply]
  simp only [ne,↓reduceIte,smul_zero,zero_add]
  simp only [action,LinearMap.comp_apply,upper,LinearMap.coe_mk,AddHom.coe_mk,submatrix_apply,
    left,right,Equiv.symm_apply_apply,fromBlocks_apply₁₂,array,of_apply]

/-- A moment row of order zero, one or two. -/
def row (h : 5 ≤ t) (i : Fin 3) : Fin t := ⟨i.val + 2,by omega⟩

/-- The first three moment rows recover the scaled Vandermonde columns. -/
theorem moment_row (h : 5 ≤ t) (u) (i : Fin 3) (j : Fin t) :
    b.action.act u (left (row h i)) (right j) = w j ^ i.val * b.F j u := by
  have x : row h i ≠ b.o := fun e => by
    have := congrArg Fin.val e
    simp [row,b.ho] at this
  have y : row h i ≠ b.a := fun e => by
    have := congrArg Fin.val e
    simp [row,b.ha] at this
  simp only [b.off,x,y,false_or,↓reduceIte]
  simp [row,F]

/-- The diagonal, the pivot and the zeroth moment recover every coefficient. -/
theorem faithful (h : 5 ≤ t) : Function.Injective b.action.act := by
  intro u v e
  have q (i j) := congrArg (fun M : Sq (t+t) => M i j) e
  funext i
  by_cases x : i = b.o
  · subst i; simpa [diag] using q (left b.o) (left b.o)
  by_cases y : i = b.a
  · subst i; simpa [off] using q (left b.o) (right b.o)
  simpa [moment_row,F,b.data _ x y] using q (left (row h 0)) (right i)

end Checks
end Incidence.BilinearTensor.Parity
