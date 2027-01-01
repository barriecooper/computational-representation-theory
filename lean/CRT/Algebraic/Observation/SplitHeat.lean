module

public import CRT.Algebraic.Observation.HeatStep
public import CRT.Algebraic.Observation.FutureState
public import CRT.Algebraic.Observation.TransportError

/-!
# Static elimination versus moving heat

Split the left half of the interval. At any positive step, retaining just
the old vertex loses a direction visible one step later. Start with
`hidden` for the family and `harmonic` for the equal split.
-/

@[expose] public section
noncomputable section
namespace Incidence.SplitHeat
open Dirichlet.Path FutureState AtlasDispatch.ErrorPropagation

/-- Two interior values in physical order. The boundary values are fixed. -/
def pair (a b c t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (row a b ((a+b)/2) t 0 z.1 z.2, row b c ((b+c)/2) t z.1 z.2 0)

/-- Eliminating the inserted vertex recovers the old energy for every
retained value. The minimiser is affine in physical distance. -/
theorem trace (a b u : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IsLeast (Set.range fun v : ℝ => v^2/a + (u-v)^2/b + u^2/(1/2))
      (u^2/(a+b) + u^2/(1/2)) := by
  constructor
  · exact ⟨a*u/(a+b), by field_simp; ring⟩
  · rintro _ ⟨v, rfl⟩
    have h : 0 ≤ ((a+b)*v-a*u)^2/(a*b*(a+b)) := by positivity
    rw [← sub_nonneg]
    convert h using 1
    field_simp
    ring

/-- For any positive split and time, even an arbitrary decoder of the
old coordinate pays half the successor split on the two signed pulses. -/
theorem hidden (a b c t : ℝ) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    (D : ℝ → ℝ) :
    t / b / ((b+c)/2) ≤
      max (dist (pair a b c t (1,0)).2 (D 0)) (dist (pair a b c t (-1,0)).2 (D 0)) := by
  have h := collision Prod.snd (fun z => (pair a b c t z).2)
    (x := (1,0)) (y := (-1,0)) rfl D
  refine le_trans ?_ h
  simp only [Real.dist_eq, pair, row, mul_zero, zero_add, add_zero, mul_one, mul_neg,
    sub_neg_eq_add]
  rw [abs_of_pos (by positivity)]
  linarith

/-- The current value and the next retained value recover the hidden
vertex. This is a decoder of a supplied history, not free look-ahead. -/
theorem recover (a b c t : ℝ) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t) (z : ℝ × ℝ) :
    ((pair a b c t z).2 - (pair a b c t (0,z.2)).2) * ((b+c)/2) * b / t = z.1 := by
  simp only [pair, row]
  field_simp
  ring

/-- Quarter, quarter, half at time step 1/32. -/
def fine := pair (1/4) (1/4) (1/2) (1/32)

/-- Sharp steps including the two possible fine failures. -/
theorem limits :
    ((1/2+1/2)/2 : ℝ) / (1/(1/2) + 1/(1/2)) = 1/8 ∧
    min (((1/4+1/4)/2 : ℝ) / (1/(1/4)+1/(1/4)))
      (((1/4+1/2)/2) / (1/(1/4)+1/(1/2))) = 1/32 := by
  norm_num

/-- The inserted site stops being harmonic. The projected first step
differs from rediscretisation, and even its own square misses step two. -/
theorem harmonic (u : ℝ) :
    fine (u/2,u) = (u/2,2*u/3) ∧
    row (1/2) (1/2) (1/2) (1/32) 0 u 0 = 3*u/4 ∧
    (fine (fine (u/2,u))).2 = u/2 := by
  simp only [fine, pair, row, Prod.mk.injEq]
  constructor
  · constructor <;> ring
  · constructor <;> ring

/-- An a priori bound on deviation from the harmonic line becomes
one third as much local defect. Initial and implementation errors remain. -/
theorem projected (z : ℝ × ℝ) (y : ℕ → ℝ) (d t : NNReal) (e : ℝ) (n : ℕ)
    (start : dist z.2 (y 0) ≤ e)
    (tube : ∀ j < n, |(fine^[j] z).1 - (fine^[j] z).2/2| ≤ 3*(d : ℝ))
    (err : ∀ j < n, dist (2*y j/3) (y (j+1)) ≤ t) :
    dist (fine^[n] z).2 (y n) ≤
      (accumulate (List.replicate n (Envelope.mk (2/3) (d+t)))).apply e := by
  apply transport fine Prod.snd (fun x => 2*x/3) z y (2/3) d t e n start _ _ err
  · intro u v
    rw [Real.dist_eq, Real.dist_eq, show 2*u/3-2*v/3 = (2/3)*(u-v) by ring, abs_mul]
    norm_num
  · intro j hj
    rw [Real.dist_eq]
    have h (w : ℝ × ℝ) : (fine w).2 - 2*w.2/3 = (w.1-w.2/2)/3 := by
      simp only [fine, pair, row]
      ring
    rw [h, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith [tube j hj]

end Incidence.SplitHeat
