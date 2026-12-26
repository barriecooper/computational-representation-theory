module

public import CRT.Algebraic.Deformation.Lifting.RadicalAction
public import CRT.Algebraic.Deformation.Lifting.MinorTransfer
public import CRT.Algebraic.Deformation.Lifting.MinorCover

/-!
# The five-slice primary action in size ten

Coordinates are d,a,x,y,z. Rows and columns are zero-based here.
The only off-diagonal entries are in the upper right five-by-five block.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Ten
open Matrix Module Graded

/-- Entries of the radical as linear forms on the five coefficients. -/
def slot : ℕ → ℕ → (Fin 5 → ℂ) →ₗ[ℂ] ℂ
  | 0,5 | 1,6 => LinearMap.proj 1
  | 0,7 | 4,8 => LinearMap.proj 2
  | 1,8 | 2,9 => LinearMap.proj 3
  | 2,8 => -LinearMap.proj 4
  | 3,7 | 4,5 => LinearMap.proj 4
  | 3,9 => -LinearMap.proj 2
  | 4,7 => -LinearMap.proj 3
  | _,_ => 0

/-- Upper right support makes the square-zero identity independent of signs. -/
def radical : (Fin 5 → ℂ) →ₗ[ℂ] Sq 10 where
  toFun u := Matrix.of fun i j =>
    if i.val < 5 ∧ 5 ≤ j.val then slot i.val j.val u else 0
  map_add' u v := by ext i j; simp; split <;> simp
  map_smul' c u := by ext i j; simp

/-- The embedded example with scalar coefficient d. -/
def bad : RadicalAction 5 10 0 where
  N := radical
  unit := by
    ext i j
    simp only [radical,LinearMap.coe_mk,AddHom.coe_mk,of_apply,Matrix.zero_apply]
    split
    · unfold slot
      split <;> norm_num [Pi.single_apply]
    · rfl
  zero u v := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro l _
    simp only [radical,LinearMap.coe_mk,AddHom.coe_mk,of_apply]
    split_ifs <;> first | omega | simp

/-- A single pencil entry in the original coefficient order. -/
theorem value (u) (i j : Fin 10) :
    bad.act u i j = (if i = j then u 0 else 0) +
      if i.val < 5 ∧ 5 ≤ j.val then slot i.val j.val u else 0 := by
  simp [RadicalAction.formula,bad,radical,Matrix.one_apply]

/-- Five entries recover the five independent coefficients. -/
theorem faithful : Function.Injective bad.act := by
  intro u v e
  have h (i j : Fin 10) := congrArg (fun M : Sq 10 => M i j) e
  funext i
  fin_cases i
  · simpa [value] using h 0 0
  · simpa [value,slot] using h 0 5
  · simpa [value,slot] using h 0 7
  · simpa [value,slot] using h 1 8
  · simpa [value,slot] using h 3 7

/-- The a-axis is rank at most two by a factorisation through its first two rows. -/
theorem thin : (mixedContraction bad.slices (Pi.single 1 1)).rank ≤ 2 := by
  rw [bad.evaluate]
  let U : Matrix (Fin 10) (Fin 2) ℂ := Matrix.of fun i j => if i.val = j.val then 1 else 0
  let V : Matrix (Fin 2) (Fin 10) ℂ := Matrix.of fun i j => if j.val = 5+i.val then 1 else 0
  suffices bad.act (Pi.single 1 1) = U * V by
    rw [this]
    exact (rank_mul_le_left _ _).trans U.rank_le_width
  ext i j
  simp only [value,Matrix.mul_apply,Fin.sum_univ_two,U,V,of_apply]
  norm_num [Pi.single_apply]
  have h (r c : ℕ) : slot r c (Pi.single 1 1) =
      if (r = 0 ∧ c = 5) ∨ (r = 1 ∧ c = 6) then 1 else 0 := by
    unfold slot
    split <;> norm_num [Pi.single_apply]; grind
  rw [h]
  split_ifs <;> first | omega | norm_num

end Incidence.BilinearTensor.Ten
