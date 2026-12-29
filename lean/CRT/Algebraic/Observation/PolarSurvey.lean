module

public import CRT.Algebraic.Observation.SkewTest
public import CRT.Algebraic.Observation.PhaseReadout

/-!
# From raw errors to an operator ball

Use a single phase schedule on singles and unordered pairs with repeats.
The origin can be reused for every phase. `surveyError` charges the
four signed scalar errors before passing to the whole matrix.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Monitor
open Matrix Module
variable {n l k : ℕ} {A D J : Sq n} {a b τ r ε : ℝ}
open ProjectiveProductPrograms ProductWitnessTangent MvPolynomial Radial
variable {m q : ℕ}

/-- A common entry cap implies an operator cap by row Cauchy.
The factor is the full number of coordinates, including both ports. -/
theorem entries {M W : Table n} (ne : 0 ≤ ε)
    (e : ∀ i j, ‖M i j - W i j‖ ≤ ε) : Near M W ((n+n : ℕ)*ε) := by
  intro x y
  let z := Sum.elim x y
  let d := (↑(n+n : ℕ) : ℝ)
  have row (i) : ‖((M-W) *ᵥ z) i‖^2 ≤ d*ε^2 * amp z^2 := by
    have h : ‖((M-W) *ᵥ z) i‖ ≤ ∑ j, ε * ‖z j‖ := by
      change ‖∑ j, (M-W) i j * z j‖ ≤ _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (e i j) (norm_nonneg _)
    apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    rw [amp_sq]
    simpa [d] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n ⊕ Fin n => ε) (fun j => ‖z j‖)
  rw [← sub_mulVec]
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (amp_nn _))
  rw [amp_sq]
  apply (Finset.sum_le_sum (fun i _ => row i)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul]
  change d * (d*ε^2 * amp z^2) ≤ (d*ε*amp z)^2
  exact le_of_eq (by ring)

/-- The actual list of permitted rays. Only these errors are charged. -/
def Pulse (x : Fin m → ℂ) :=
  x = 0 ∨ (∃ i, x = Pi.single i 1) ∨ ∃ i j, x = Pi.single i 1 + Pi.single j 1

/-- Each scheduled raw scalar evaluation may be corrupted adversarially. -/
def Raw (p : TupleProgram m k Unit) (y : (Fin m → ℂ) → Fin q → ℂ) (ε : ℝ) :=
  ∀ x, Pulse x → ∀ s, ‖y x s - eval (phase s • x) (p.output ())‖ ≤ ε

/-- The measured polar table in physical order. -/
def estimate (n : ℕ) (y : (Fin (n+n) → ℂ) → Fin q → ℂ) : Table n :=
  (polarMatrix (fun x => weightTwo (y x))).submatrix finSumFinEquiv finSumFinEquiv

private theorem four (a b c d A B C D : ℂ) (ha : ‖a-A‖ ≤ ε) (hb : ‖b-B‖ ≤ ε)
    (hc : ‖c-C‖ ≤ ε) (hd : ‖d-D‖ ≤ ε) :
    ‖a-b-c+d-(A-B-C+D)‖ ≤ 4*ε := by
  rw [show a-b-c+d-(A-B-C+D) = (a-A)-(b-B)-(c-C)+(d-D) by abel]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) hd).trans
  linarith [norm_sub_le (a-A) (b-B)]

/-- Finite, degree-safe operator certificate from raw observations of an
unknown program. The estimate is never assumed to be a feasible bank. -/
theorem surveyError (h : 2 < q) (d : 2^k < q) (ne : 0 ≤ ε)
    {p : TupleProgram (n+n) k Unit} {y : (Fin (n+n) → ℂ) → Fin q → ℂ}
    (raw : Raw p y ε) : Near (estimate n y) (polar n p) ((n+n : ℕ)*(4*ε)) := by
  have bound (x) (a : Pulse x) :
      ‖weightTwo (y x) - eval x (homogeneousComponent 2 (p.output ()))‖ ≤ ε := by
    rw [← rayRead h d p x]
    exact weightError (by omega) _ _ _ (raw x a)
  apply entries (by positivity)
  intro i j
  let I := (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n+n)) i
  let J := (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n+n)) j
  exact four _ _ _ _ _ _ _ _ (bound _ (.inr (.inr ⟨I,J,rfl⟩)))
    (bound _ (.inr (.inl ⟨I,rfl⟩))) (bound _ (.inr (.inl ⟨J,rfl⟩))) (bound _ (.inl rfl))

end Incidence.Pure.Monitor
