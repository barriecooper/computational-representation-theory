module

public import CRT.Algebraic.Observation.SkewTest

/-!
# The fixed-pin margin for every register bank

Above half a port, the cheap response of two directions can be matched
by conjugate rotation. Combining the mixed skew test with that match
gives `fixedMargin`, with no singular gap or pure tariff.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Monitor
open Matrix Module
variable {n l k : ℕ} {A D J : Sq n} {a b τ r ε : ℝ}
open ProjectiveProductPrograms

private theorem pos {x y : Fin n → ℂ} (h : energy x + energy y = 0) :
    (x,y) = (0,0) := by
  have e := size_sq x y
  rw [h,sq_eq_zero_iff] at e
  have z : WithLp.toLp 2 (Sum.elim x y) = 0 := norm_eq_zero.mp e
  exact Prod.ext (funext fun i => congrArg (fun v => v.ofLp (Sum.inl i)) z)
    (funext fun i => congrArg (fun v => v.ofLp (Sum.inr i)) z)

private theorem contrast (t : Rotation J) {x y : Fin n → ℂ}
    (h : loss J a b x y ≤ r * (energy x + energy y)) :
    2*(a+b-r)*(energy x+energy y) ≤
      (a-b)*(energy (y+J *ᵥ x) - energy (y-J *ᵥ x)) := by
  unfold loss at h
  linear_combination 2*h - (a+b)*(pairEnergy t x y)

/-- Even a hand-picked plane has a minimum residual at fixed loss.
This statement only needs transpose symmetry. -/
theorem margin (t : Rotation J) (sa : A.IsSymm) (sd : D.IsSymm)
    (w : b ≤ a) (ht : 0 ≤ τ) (d : n < 2*l)
    (p : Plane (block A 1 D) J l a b τ r) : a+b-r ≤ (a-b)*τ := by
  obtain ⟨X,Y,i,h,c⟩ := p
  let P := Y + J.mulVecLin.comp X
  let L := (starL' ℝ (A := Fin n → ℂ)).toLinearEquiv.toLinearMap.comp
    (J.mulVecLin.restrictScalars ℝ)
  obtain ⟨u,v,nz,e⟩ := paired P L (by simpa using d)
  have low := cross t (X u) (Y u) (X v) (Y v) e
  have up := skewUpper sa sd ht (h u) (h v)
  rw [size_sq,size_sq] at up
  have nn (x : Fin l → ℂ) : 0 ≤ energy (X x) + energy (Y x) := by
    rw [← size_sq]; exact sq_nonneg _
  have strictly : 0 < energy (X u) + energy (Y u) + (energy (X v) + energy (Y v)) := by
    by_contra! z
    have aux (x : Fin l → ℂ) (r : energy (X x) + energy (Y x) = 0) : x = 0 :=
      i (by simpa using pos r)
    exact nz (Prod.ext (aux u (by linarith [nn u,nn v])) (aux v (by linarith [nn u,nn v])))
  apply (mul_le_mul_iff_left₀ strictly).mp
  have g := sub_nonneg.mpr w
  linear_combination (contrast t (c u) + contrast t (c v) + (a-b)*low)/2 + (a-b)*up

/-- Apply the obstruction to any program with immutable mixed pins,
even if the tested response is perturbed. -/
theorem fixedMargin (t : Rotation J) (w : b ≤ a) (d : n < 2*l)
    {p : TupleProgram (n+n) k Unit} (z : polar n p = block A 1 D)
    {W : Table n} (e : Near (polar n p) W ε) (ht : 0 ≤ τ+ε)
    (pl : Plane W J l a b τ r) : a+b-r ≤ (a-b)*(τ+ε) := by
  have f := ofProgram z
  rw [z] at e
  exact margin t f.1 f.2.1 w ht d (pl.shift e)

end Incidence.Pure.Monitor
