module

public import CRT.Algebraic.Observation.IntegerRisk

/-!
# Moving the fractional support beats every rounding on it

With six raw readings the optimal fractional allocation is unavailable.
Two hidden polynomials cover all seven counts. A second location at 0.91
instead of 0.9 permits a strictly smaller guarantee.
-/

@[expose] public section
noncomputable section
namespace Incidence.ProductWitnessTangent.Experiment.IntegerRisk.Six
open Capped

/-- At these radii even the optional full-interval displacement cap is slack
or attained. The product slot and its compensator move in opposite directions. -/
theorem physical {a l c b : ℂ} (ha : ‖a‖ ≤ 41/121) (hl : ‖l‖ ≤ 4)
    (hc : ‖c‖ ≤ 2) (hb : ‖b‖ ≤ 1) (t : ℝ) (ht : |t| ≤ 1) :
    ‖a*t‖ ≤ 4 ∧ ‖l*t‖ ≤ 4 ∧ ‖pulse c b t‖ ≤ 4 ∧ ‖-pulse c b t‖ ≤ 4 := by
  have h : ‖pulse c b t‖ ≤ 4 := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    linarith [mul_le_of_le_one_right (norm_nonneg c) ht,
      mul_le_of_le_one_right (norm_nonneg b) (show |t|^2 ≤ 1 by nlinarith [abs_nonneg t])]
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_neg]
  exact ⟨(mul_le_of_le_one_right (norm_nonneg a) ht).trans (by linarith),
    (mul_le_of_le_one_right (norm_nonneg l) ht).trans hl,h,h⟩

/-- Every fixed six-reading rule on the two fractional sites, including
single-site lists, incurs at least this rational error. -/
theorem old {q : Fin 6 → Query} {D : (Fin 6 → ℂ) → ℂ} {r : ℝ}
    (sites : ∀ i, (q i).y = 2 ∨ (q i).y = 9/10)
    (hd : Guarantees q (41/121) 4 2 1 6 D r) : 3309/2000 ≤ r := by
  let p (i : Fin 6) := (q i).y = 2
  let k := ∑ i, if p i then (1 : ℕ) else 0
  let P (l y : ℝ) := 41/121 + l*y + 3309/2000*y^2
  have bound (l : ℝ) (hl : |l| ≤ 4)
      (cost : (k : ℝ) * (P l 2 ^ 2 - P l (9/10) ^ 2) + 6 * P l (9/10) ^ 2 ≤ 6) :
      3309/2000 ≤ r := by
    apply hidden (a := 41/121) (by norm_num) hl (by norm_num) (by norm_num) _ hd
    apply countBound p _ (P l 2 ^ 2) (P l (9/10) ^ 2)
    · intro i hi
      rw [show (q i).y = 2 from hi]
    · intro i hi
      rw [(sites i).resolve_left hi]
    · simpa only [Fintype.card_fin,Nat.cast_ofNat] using cost
  by_cases h : k ≤ 1
  · have hk : (k : ℝ) ≤ 1 := by exact_mod_cast h
    apply bound (-14/5) (by norm_num)
    unfold P
    linarith
  · have hk : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    apply bound (-6027/2000) (by norm_num)
    unfold P
    linarith

/-- Two endpoint readings and two opposite pairs at the moved site. -/
def moved : Fin 6 → Query :=
  let u : Query := ⟨1,91/100,by norm_num,by norm_num,by norm_num,by norm_num⟩
  let v : Query := ⟨-1,91/100,by norm_num,by norm_num,by norm_num,by norm_num⟩
  ![plus,minus,u,v,u,v]

/-- Raw row after expanding the two signed averages. -/
def decode (x : Fin 6 → ℂ) :=
  25/109*(x 0-x 1) - 2500/9919*(x 2-x 3+x 4-x 5)

/-- A rational ceiling rounded upwards after combining noise and bias. -/
theorem upper : Guarantees moved (41/121) 4 2 1 6 decode (165447/100000) := by
  let w : Fin 6 → ℝ := ![25/109,-25/109,-2500/9919,2500/9919,-2500/9919,2500/9919]
  let R : ℝ := 165447/100000 - 50/91*(41/121)
  rw [show (165447/100000 : ℝ) = |(-50/91 : ℝ)| * (41/121) + R by norm_num [R]]
  apply row w (by norm_num [R])
  · intro a l c b z
    norm_num [Fin.sum_univ_succ,decode,w,signal,moved,raw,plus,minus,pulse]
    ring
  · norm_num [Fin.sum_univ_succ,w,R]

/-- Strict separation against all old-support schedules and estimators. -/
theorem strictGain {q : Fin 6 → Query} {D : (Fin 6 → ℂ) → ℂ} {r : ℝ}
    (sites : ∀ i, (q i).y = 2 ∨ (q i).y = 9/10)
    (hd : Guarantees q (41/121) 4 2 1 6 D r) :
    Guarantees moved (41/121) 4 2 1 6 decode (165447/100000) ∧ 165447/100000 < r :=
  ⟨upper,lt_of_lt_of_le (by norm_num) (old sites hd)⟩

end Incidence.ProductWitnessTangent.Experiment.IntegerRisk.Six
