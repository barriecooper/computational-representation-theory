module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Fixed-target product observations
The loss tests every low coefficient. Only the tail is bounded.
The factorization lemma makes the polynomial class exact over ℂ.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open Polynomial
variable {n : ℕ} {H : ℝ}

private theorem cut (a b : ℕ) (p : ℂ[X]) (h : p.natDegree ≤ a+b) :
    ∃ f g : ℂ[X], f.natDegree ≤ a ∧ g.natDegree ≤ b ∧ p = f*g := by
  induction a generalizing p with
  | zero => exact ⟨1,p,by simp,by simpa using h,by simp⟩
  | succ a ih =>
    by_cases e : p.natDegree ≤ b
    · exact ⟨1,p,by simp,e,by simp⟩
    have nz : p ≠ 0 := by rintro rfl;simp at e
    obtain ⟨z,r⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree nz];exact_mod_cast (show p.natDegree ≠ 0 by omega))
    obtain ⟨q,d⟩ := dvd_iff_isRoot.mpr r
    subst p
    rw [natDegree_mul (X_sub_C_ne_zero z) (right_ne_zero_of_mul nz),natDegree_X_sub_C] at h
    obtain ⟨f,g,u,v,rfl⟩ := ih q (by omega)
    refine ⟨(X-C z)*f,g,?_,v,(mul_assoc _ _ _).symm⟩
    exact natDegree_mul_le.trans (by rw [natDegree_X_sub_C];omega)

/-- Every complex polynomial through degree 2n−2 occurs, including zero. -/
theorem factors (hn : 2 ≤ n) (p : ℂ[X]) :
    p.natDegree ≤ 2*n-2 ↔ ∃ f g : ℂ[X], f.natDegree < n ∧ g.natDegree < n ∧ p = f*g := by
  constructor
  · intro h
    obtain ⟨f,g,u,v,w⟩ := cut (n-1) (n-1) p (by omega)
    exact ⟨f,g,by omega,by omega,w⟩
  rintro ⟨f,g,u,v,rfl⟩
  exact natDegree_mul_le.trans (by omega)

/-- Unrestricted low coefficients and a common absolute cap on all remaining ones. -/
def Allowed (n : ℕ) (H : ℝ) (p : ℂ[X]) :=
  p.natDegree ≤ 2*n-2 ∧ ∀ j, n ≤ j → ‖p.coeff j‖ ≤ H

/-- A decoder sees only the noisy product samples. The predicate E
specifies the admissible additive errors. -/
def Risk (z : Fin n → ℂ) (H : ℝ) (E : (Fin n → ℂ) → Prop)
    (F : (Fin n → ℂ) → Fin n → ℂ) (L : ℝ) :=
  ∀ p : ℂ[X], Allowed n H p → ∀ e, E e →
    ∀ k : Fin n, ‖F (fun j => p.eval (z j) + e j) k - p.coeff k.val‖ ≤ L

/-- Inclusive worst-case tolerance for arbitrary reconstruction. -/
def Possible (z : Fin n → ℂ) (H : ℝ) (E : (Fin n → ℂ) → Prop) (L : ℝ) :=
  ∃ F, Risk z H E F L

/-- Two opposite targets with one common observation. -/
theorem opposite (x y : ℂ) {L : ℝ} (a : ‖y-x‖ ≤ L) (b : ‖y- -x‖ ≤ L) :
    ‖x‖ ≤ L := by
  have h := norm_sub_le (y- -x) (y-x)
  rw [show y- -x-(y-x) = (2:ℂ)*x by ring,norm_mul] at h
  norm_num at h
  rw [sub_neg_eq_add] at b
  linarith

/-- If both signs can be cancelled, every estimator pays this coordinate loss. -/
theorem hidden {z : Fin n → ℂ} {E : (Fin n → ℂ) → Prop} {L : ℝ}
    (h : Possible z H E L) (p : ℂ[X]) (a : Allowed n H p)
    (pos : E (fun i => p.eval (z i))) (neg : E (fun i => -p.eval (z i))) (k : Fin n) :
    ‖p.coeff k.val‖ ≤ L := by
  obtain ⟨F,r⟩ := h
  apply opposite _ (F 0 k)
  · simpa [show (fun _ : Fin n => (0 : ℂ)) = 0 from rfl] using r p a _ neg k
  have m : Allowed n H (-p) := by simpa [Allowed] using a
  simpa [show (fun _ : Fin n => (0 : ℂ)) = 0 from rfl] using r (-p) m _ pos k

end Incidence.BilinearTensor.Noisy
