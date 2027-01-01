module

public import CRT.Algebraic.Observation.ResistanceRefinement
public import CRT.Algebraic.Affine.GraphDeformation

/-!
# Which geometry does a heat step see?

Use the resistance path with physical position as resistance coordinate.
`incidence_step` identifies an interior row of the Euler operator.
`monotone_iff` tests the whole Dirichlet update, including necessity at
a vertex adjacent to an endpoint.
-/

@[expose] public section
noncomputable section
namespace Incidence.Dirichlet.Path
open Finset AffineGraph

/-- Euler at one interior vertex with adjacent lengths a and b, mass m,
step t and three consecutive field values. -/
def row (a b m t l u r : ℝ) : ℝ :=
  (1 - t * (1/a + 1/b) / m) * u + t / a / m * l + t / b / m * r

/-- Advance the finite prefix. The first and last vertices are fixed
to zero, as is the unused tail. Input fields have zero endpoints. -/
def heat (p m : ℕ → ℝ) (n : ℕ) (t : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => if i+1 < n then
      row (p (i+1)-p i) (p (i+2)-p (i+1)) (m (i+1)) t (x i) (x (i+1)) (x (i+2))
    else 0

variable {n i : ℕ} {p m : ℕ → ℝ} {a b t u : ℝ}

/-- Euler replaces both boundary rows with the zero boundary condition. -/
theorem ends (p m : ℕ → ℝ) (n : ℕ) (t : ℝ) (x : ℕ → ℝ) :
    heat p m n t x 0 = 0 ∧ heat p m n t x n = 0 := by
  cases n <;> simp [heat]

/-- With the conductances in `graph`, the generator is the negative
mass-normalised Laplacian. The identity is only for interior rows. -/
theorem incidence_step (hi : i+1 < n) (p m : ℕ → ℝ) (t : ℝ) (x : ℕ → ℝ) :
    heat p m n t x (i+1) = x (i+1) - t *
      (chain n).laplacian m (fun e => (p (e.val+1)-p e.val)⁻¹) x (i+1) := by
  let w := fun k => (p (k+1)-p k)⁻¹ * (x (k+1)-x k)
  rw [heat, ite_eq_left hi, Graph.laplacian, Graph.incidenceAdjoint]
  change _ = x (i+1) - t * ((∑ e : Fin n, ((if e.val+1 = i+1 then w e.val else 0)
    - (if e.val = i+1 then w e.val else 0))) / m (i+1))
  rw [Finset.sum_sub_distrib]
  have single (k : ℕ) (hk : k < n) :
      (∑ e : Fin n, if e.val = k then w e.val else 0) = w k := by
    rw [Finset.sum_eq_single (⟨k,hk⟩ : Fin n)]
    · simp
    · exact fun e _ he => ite_eq_right fun h => he (Fin.ext h)
    · simp
  simp only [Nat.add_right_cancel_iff, single _ hi, single i (by omega)]
  simp only [row, w, div_eq_mul_inv]
  ring

/-- The diagonal changes sign at mass divided by total conductance. -/
theorem diagonal (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    0 ≤ 1 - t * (1/a + 1/b) / u ↔ t ≤ u / (1/a + 1/b) := by
  rw [sub_nonneg, div_le_iff₀ hu, one_mul, le_div_iff₀ (by positivity : 0 < 1/a+1/b)]

/-- Lump the two half edges. The bound becomes half the product of
physical lengths, including equality. -/
theorem lumped (ha : 0 < a) (hb : 0 < b) :
    ((a+b)/2) / (1/a + 1/b) = a*b/2 := by
  field_simp
  ring

/-- Exact order criterion on the zero-ended state space. A pulse at
any failing site witnesses necessity, even for a single free vertex. -/
theorem monotone_iff (hp : StrictMono p) (hm : ∀ j, 0 < m j) (ht : 0 ≤ t) :
    (∀ x y : ℕ → ℝ, x 0 = 0 → x n = 0 → y 0 = 0 → y n = 0 → x ≤ y →
      heat p m n t x ≤ heat p m n t y) ↔
    ∀ i, i+1 < n → t ≤ m (i+1) / (1/(p (i+1)-p i) + 1/(p (i+2)-p (i+1))) := by
  have pos (i : ℕ) := sub_pos.mpr (hp (Nat.lt_succ_self i))
  constructor
  · intro h i hi
    let y : ℕ → ℝ := fun j => if j = i+1 then 1 else 0
    have e := h 0 y rfl rfl (by simp [y]) (by simp [y, hi.ne'])
      (by intro j; simp [y]; split <;> norm_num) (i+1)
    rw [← diagonal (pos i) (pos (i+1)) (hm _)]
    simpa [heat, hi, row, y, show i+2 ≠ i+1 by omega] using e
  · intro h x y _ _ _ _ xy j
    cases j with
    | zero => exact le_rfl
    | succ i =>
      simp only [heat]
      split
      · rename_i hi
        have e := (diagonal (pos i) (pos (i+1)) (hm _)).mpr (h i hi)
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (xy _) e)
          (mul_le_mul_of_nonneg_left (xy _) (div_nonneg (div_nonneg ht (pos i).le)
            (hm _).le))) (mul_le_mul_of_nonneg_left (xy _)
              (div_nonneg (div_nonneg ht (pos (i+1)).le) (hm _).le))
      · exact le_rfl

end Incidence.Dirichlet.Path
