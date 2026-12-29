module

public import CRT.Algebraic.Observation.ConeDual
public import CRT.Algebraic.Deformation.Results.Minimal

/-!
# Two finite observations of the mixed minimum witness

Use the two products and subtraction of `binaryWitness true`.
The three independent coefficients are the y entry of the first
left factor and the y and constant entries of the first readout.
-/

@[expose] public section
noncomputable section
namespace Incidence.ProductWitnessTangent

/-- First output after the three physical edits, with no truncation. -/
def edited (u v w x y : ℂ) := (x+u*y)*(x+y) - x*y + v*y+w

/-- Exact measured change at zero first input. -/
theorem editedSample (u v w y : ℂ) : edited u v w 0 y - edited 0 0 0 0 y = u*y^2+v*y+w := by
  unfold edited
  ring

/-- Unweighted squared size in the three permitted slots. -/
def slotMass (u v w : ℂ) := ‖u‖^2 + ‖v‖^2 + ‖w‖^2

/-- Sum of squares of two first-output residuals at the given inputs. -/
def readMass (a b u v w : ℂ) := ‖u*a^2+v*a+w‖^2 + ‖u*b^2+v*b+w‖^2

private theorem scalar (x y z : ℝ) :
    32*x^2 ≤ 3*(x^2+y^2+z^2)+64*((x+y+z)^2+(4*x+2*y+z)^2) := by
  linear_combination
    1059 * sq_nonneg (x + 192/353*y + 320/1059*z) +
    3427/353 * sq_nonneg (y + 6336/3427*z) + 11515/10281 * sq_nonneg z

/-- Multiplier two for squared cutoff 1/64 and damage cap 1/8. -/
theorem witnessCertificate (u v w : ℂ) :
    ‖u‖^2 - 1/8*slotMass u v w ≤ 2*(readMass 1 2 u v w - 1/64*slotMass u v w) := by
  norm_num [slotMass,readMass,Complex.sq_norm,Complex.normSq_apply]
  linear_combination scalar u.re v.re w.re/32 + scalar u.im v.im w.im/32

/-- Every quiet observation within the specified gain error protects
the hidden quadratic coefficient. Only the one-sided drift bound is needed. -/
theorem witnessSafe (u v w : ℂ) (observed : ℝ)
    (drift : Real.sqrt (readMass 1 2 u v w) ≤ observed + Real.sqrt (slotMass u v w)/40)
    (quiet : observed ≤ Real.sqrt (slotMass u v w)/10) :
    ‖u‖^2 ≤ slotMass u v w/8 := by
  have d : Real.sqrt (readMass 1 2 u v w) ≤ Real.sqrt (slotMass u v w)/8 := by linarith
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) d 2
  rw [Real.sq_sqrt (by unfold readMass; positivity),div_pow,
    Real.sq_sqrt (by unfold slotMass; positivity)] at h
  linarith [witnessCertificate u v w]

/-- The rival misses a line with damage fraction one fifth even at zero drift. -/
theorem witnessMiss : readMass 0 2 1 (-2) 0 = 0 ∧
    slotMass 1 (-2) 0/8 < ‖(1:ℂ)‖^2 := by
  norm_num [readMass,slotMass,Complex.sq_norm,Complex.normSq_apply]

end Incidence.ProductWitnessTangent
