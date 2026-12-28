module

public import CRT.Algebraic.Observation.PhaseGap
public import CRT.Algebraic.Observation.JetSeparation

/-!
# A forward cyclic experiment

Rotation permutes the marked outputs. Its first two characters differ
on the generator. Reading all channels once buys exact cancellation.
-/

@[expose] public section
noncomputable section
namespace Incidence.Phase
variable {q : ℕ} {ω : ℂ} {S K r : ℝ}

/-- The unit forward steps of the ordered orbit. -/
def orbit (q : ℕ) (ω : ℂ) (j : Fin q) := ω^j.val

/-- The generator increments the channel including wraparound. -/
theorem rotate [NeZero q] (root : ω^q = 1) (j : Fin q) :
    orbit q ω (j+1) = orbit q ω j * ω := by
  unfold orbit
  rw [← pow_succ]
  by_cases h : j.val+1 < q
  · simp [Fin.val_add,Nat.add_mod_mod,Nat.mod_eq_of_lt h]
  · have e : j.val+1 = q := by omega
    have w : j+1 = 0 := by
      apply Fin.ext
      simp [Fin.val_add,Nat.add_mod_mod,e]
    rw [w,e,root,Fin.val_zero,pow_zero]

/-- Exact equivariance of the gate, including the tied quadratic term. -/
theorem equivariant [NeZero q] (root : ω^q = 1) (j : Fin q) (z κ : ℂ) :
    gate (orbit q ω j) (ω*z) κ = gate (orbit q ω (j+1)) z κ := by
  rw [rotate root]
  simp only [gate,mul_assoc]

/-- Scalar input column in a marked array. -/
def column (x : Fin q → ℂ) : ℂ →ₗ[ℂ] (Fin q → ℂ) where
  toFun c j := x j*c
  map_add' _ _ := by funext; simp [mul_add]
  map_smul' _ _ := by funext; simp; ring

/-- Channel shift on the actual observation space. -/
def shift (q : ℕ) [NeZero q] : (Fin q → ℂ) →ₗ[ℂ] (Fin q → ℂ) where
  toFun y j := y (j+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The two observed columns intertwine distinct characters. -/
theorem distinct [NeZero q] (root : ω^q = 1) (nz : ω ≠ 0) (ne : ω ≠ 1) :
    Function.Injective ((column (fun j => orbit q ω j ^ 2)).range.mkQ.comp
      (column (orbit q ω))) := by
  apply Jet.characters _ _ (shift q) ω (ω^2)
  · intro e
    apply ne
    exact (mul_left_cancel₀ nz (show ω*ω = ω*1 by rw [← pow_two,← e,mul_one]))
  · intro v w h
    simpa [column,orbit] using congrFun h 0
  · intro v
    funext j
    change orbit q ω (j+1)*v = orbit q ω j*(ω*v)
    rw [rotate root,mul_assoc]
  · intro v
    funext j
    change orbit q ω (j+1)^2*v = orbit q ω j^2*(ω^2*v)
    rw [rotate root,mul_pow,mul_assoc]

/-- Any nontrivial unit root gives a globally optimal forward list.
The competitors may use arbitrary bounded complex steps. -/
theorem forward [NeZero q] (root : ω^q = 1) (ne : ω ≠ 1) (unit : ‖ω‖ = 1)
    (hr : 0 < r) (hs : r ≤ S) (hk : 0 ≤ K) :
    Safe (orbit q ω) S K r (demod (orbit q ω)) r ∧
    ∀ (x : Fin q → ℂ), (∀ i, ‖x i‖ ≤ 1) → ∀ D R, Safe x S K r D R → r ≤ R := by
  refine ⟨balanced (fun i => by simp [orbit,norm_pow,unit]) ?_ hr.le,
    fun _ step _ _ hd => floorBound hd hr hs hk step⟩
  unfold orbit
  rw [Fin.sum_univ_eq_sum_range (fun i => ω^i)]
  exact (mul_eq_zero.mp ((geom_sum_mul ω q).trans (sub_eq_zero.mpr root))).resolve_right
    (sub_ne_zero.mpr ne)

/-- With real steps, zero correlation is the cubic moment test.
Unit magnitude forces the cubic and first moments to coincide. -/
theorem moment {I : Type} [Fintype I] [Nonempty I] (x : I → ℂ) (t : I → ℝ)
    (unit : ∀ i, ‖x i‖ = 1) (step : ∀ i, |t i| ≤ 1)
    (hr : 0 < r) (hs : r < S) (hk : 0 < K) :
    (∃ D, Safe (fun i => (t i:ℂ)*x i) S K r D r) ↔
      (∀ i, |t i| = 1) ∧ ∑ i, (t i:ℂ)^3*x i = 0 := by
  rw [criterion hr hs hk (by simpa [norm_mul,unit,Complex.norm_real])]
  simp only [norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs]
  apply and_congr_right
  intro e
  have cube (i : I) : (t i:ℂ)^3 = t i := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (e i) with h|h <;> norm_num [h]
  simp only [cube]

/-- For a nonreal cubic root the three real signed counts must agree. -/
theorem triple (eqn : 1+ω+ω^2 = 0) (im : ω.im ≠ 0) (a b c : ℝ) :
    (a:ℂ)+b*ω+c*ω^2 = 0 ↔ a = b ∧ b = c := by
  have h : (a:ℂ)+b*ω+c*ω^2 = ((a-c:ℝ):ℂ)+((b-c:ℝ):ℂ)*ω := by
    push_cast
    linear_combination (c:ℂ)*eqn
  rw [h]
  constructor
  · intro e
    have i := congrArg Complex.im e
    simp [Complex.mul_im] at i
    have bc := sub_eq_zero.mp (i.resolve_right im)
    simp [bc] at e
    exact ⟨(Complex.ofReal_injective (sub_eq_zero.mp e)).trans bc.symm,bc⟩
  · rintro ⟨rfl,rfl⟩
    simp

end Incidence.Phase
