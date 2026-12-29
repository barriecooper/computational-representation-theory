module

public import CRT.Algebraic.Observation.QuietTransfer

/-!
# One multiplier for a homogeneous cone

`multiplier` is the two-form S-lemma with a strictly feasible direction.
Rotate a pair of vectors until both are on the boundary. This works
over real spaces, including the underlying real space of a complex bank.
-/

@[expose] public section
noncomputable section
namespace Incidence.Guard
open LinearMap Module
open scoped InnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Only continuity, quadratic scaling and a two-vector rotation identity
are needed for separating the two signs of the constraint. -/
structure Form (f : V → ℝ) : Prop where
  /-- Continuity for the intermediate value step. -/
  cont : Continuous f
  /-- Real scalar homogeneity. -/
  scale : ∀ a : ℝ, ∀ x, f (a • x) = a^2 * f x
  /-- The trace on a pair is preserved up to the squared scaling. -/
  rotate : ∀ (x y : V) (a b : ℝ),
    f (a • x + b • y) + f (b • x - a • y) = (a^2+b^2)*(f x+f y)

variable {f h : V → ℝ}

private theorem balance (a : Form f) (b : Form h)
    (pass : ∀ x, f x ≤ 0 → h x ≤ 0) {x y : V}
    (p : 0 < f x) (q : f x + f y = 0) : h x + h y ≤ 0 := by
  let w (t : ℝ) := t • x + (1-t) • y
  have m : (0 : ℝ) ∈ Set.Icc ((f ∘ w) 0) ((f ∘ w) 1) := by
    simp [w]
    constructor <;> linarith
  obtain ⟨t,_,e⟩ := intermediate_value_Icc (f := f ∘ w) zero_le_one
    ((a.cont.comp (show Continuous w by unfold w; fun_prop)).continuousOn) m
  change f (t • x + (1-t) • y) = 0 at e
  have r := a.rotate x y t (1-t)
  rw [q,mul_zero,e,zero_add] at r
  have v := add_nonpos (pass _ e.le) (pass _ r.le)
  rw [b.rotate] at v
  exact nonpos_of_mul_nonpos_right v (by nlinarith [sq_nonneg (t-1/2)])

private theorem compare (a : Form f) (b : Form h)
    (pass : ∀ x, f x ≤ 0 → h x ≤ 0) {x y : V}
    (p : 0 < f x) (q : f y < 0) : h x / f x ≤ h y / f y := by
  have g := a.scale (Real.sqrt (-f y)) x
  have k := a.scale (Real.sqrt (f x)) y
  rw [Real.sq_sqrt (neg_nonneg.mpr q.le)] at g
  rw [Real.sq_sqrt p.le] at k
  have r := balance a b pass (x := Real.sqrt (-f y) • x) (y := Real.sqrt (f x) • y)
    (by rw [g]; exact mul_pos (neg_pos.mpr q) p) (by rw [g,k]; ring)
  rw [b.scale,b.scale,Real.sq_sqrt (neg_nonneg.mpr q.le),Real.sq_sqrt p.le] at r
  rw [le_div_iff_of_neg q,div_mul_eq_mul_div,le_div_iff₀ p]
  linarith

/-- A single nonnegative multiplier is necessary and sufficient for
the entire cone under strict feasibility. Equality at the cutoff counts. -/
theorem multiplier (a : Form f) (b : Form h) (strict : ∃ y, f y < 0) :
    (∀ x, f x ≤ 0 → h x ≤ 0) ↔ ∃ g : ℝ, 0 ≤ g ∧ ∀ x, h x ≤ g * f x := by
  refine ⟨fun pass => ?_,fun ⟨g,p,u⟩ x e => (u x).trans (mul_nonpos_of_nonneg_of_nonpos p e)⟩
  let S : Set ℝ := insert 0 {z | ∃ x, 0 < f x ∧ z = h x / f x}
  have ne : S.Nonempty := ⟨0,Set.mem_insert _ _⟩
  have ub (y) (q : f y < 0) : h y / f y ∈ upperBounds S := by
    rintro z (rfl|⟨x,p,rfl⟩)
    · exact div_nonneg_of_nonpos (pass y q.le) q.le
    exact compare a b pass p q
  obtain ⟨y,q⟩ := strict
  have bounded : BddAbove S := ⟨_,ub y q⟩
  refine ⟨sSup S,le_csSup bounded (Set.mem_insert _ _),fun x => ?_⟩
  rcases lt_trichotomy (f x) 0 with d|d|d
  · exact (le_div_iff_of_neg d).mp (csSup_le ne (ub x d))
  · rw [d,mul_zero]; exact pass x d.le
  exact (div_le_iff₀ d).mp (le_csSup bounded (.inr ⟨x,d,rfl⟩))

/-- Squared gain minus a scalar energy tariff, with any output dimension. -/
theorem form {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] U) (t : ℝ) :
    Form (fun x => ‖T x‖^2 - t*‖x‖^2) := by
  constructor
  · exact (T.continuous_of_finiteDimensional.norm.pow 2).sub
      (continuous_const.mul (continuous_norm.pow 2))
  · intro a x
    simp only [map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  intro x y a b
  simp only [map_add,map_sub,map_smul,norm_add_sq_real,norm_sub_sq_real,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right]
  ring

end Incidence.Guard
