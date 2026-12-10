module

public import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Incidence.QuadraticFeedback

variable {R : Type*} [CommRing R]

/-- The marked residual of the equation z = x + a z². -/
def residual (a x z : R) : R := z - x - a * z ^ 2

def slope (a z : R) : R := 1 - 2 * a * z

theorem residual_expansion (a x z dx dz : R) :
    residual a (x + dx) (z + dz) =
      residual a x z + (slope a z * dz - dx) - a * dz ^ 2 := by
  unfold residual slope
  ring

/-- A first-order lift of the input increment must lie in the image of
multiplication by the marked state slope. -/
theorem firstOrder_critical_iff (a z dx : R) (critical : slope a z = 0) :
    (∃ dz : R, slope a z * dz - dx = 0) ↔ dx = 0 := by
  simp [critical]

theorem critical_value {F : Type*} [Field F] [CharZero F] (a : F) (ha : a ≠ 0) :
    slope a (1 / (2 * a)) = 0 ∧ residual a (1 / (4 * a)) (1 / (2 * a)) = 0 := by
  constructor <;> simp only [slope, residual] <;> field_simp <;> ring

end Incidence.QuadraticFeedback
