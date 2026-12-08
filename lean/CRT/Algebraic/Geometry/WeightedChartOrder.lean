module

public import CRT.Algebraic.Geometry.WeightedChartPrograms
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

@[expose] public section

namespace Incidence.WeightedChart

open MvPolynomial
open MELMultivariateFiltration ProjectiveProductPrograms
open PlaneBlowup (Direction direction direction_eq_iff)

noncomputable def transverse (n : ℕ) : Polynomials 2 →ₐ[ℂ] Polynomials 2 :=
  aeval ![X 0 ^ n, X 1]

noncomputable def firstChart (n : ℕ) (a b : ℂ) : (Fin (n + 1) → ℂ) × Direction :=
  (fun i => a * b ^ i.val, direction 1 b (Or.inl one_ne_zero))

noncomputable def secondChart (n : ℕ) (c d : ℂ) : (Fin (n + 1) → ℂ) × Direction :=
  (fun i => c * d ^ (n - i.val), direction d 1 (Or.inr one_ne_zero))

theorem firstProjection_eval (n : ℕ) (a b : ℂ) (i : Fin (n + 1)) :
    eval ![a, b] (firstProjection n i) = (firstChart n a b).1 i := by
  simp [firstProjection, firstChart]

theorem secondProjection_eval (n : ℕ) (c d : ℂ) (i : Fin (n + 1)) :
    eval ![c, d] (secondProjection n i) = (secondChart n c d).1 i := by
  simp [secondProjection, firstProjection, secondChart, Fin.rev]

/-- The two charts agree as actual ordered tuples with their projective
direction. The weight appears in the transverse-coordinate equation. -/
theorem chart_transition (n : ℕ) {a b c d : ℂ} :
    firstChart n a b = secondChart n c d ↔ b ≠ 0 ∧ d = b⁻¹ ∧ c = a * b ^ n := by
  constructor
  · intro h
    have hab : direction 1 b (Or.inl one_ne_zero) = direction d 1 (Or.inr one_ne_zero) :=
      congrArg Prod.snd h
    have he : b * d = 1 := by simpa using (direction_eq_iff.mp hab).symm
    have hb : b ≠ 0 := by intro he'; simp [he'] at he
    refine ⟨hb, mul_left_cancel₀ hb (he.trans (mul_inv_cancel₀ hb).symm), ?_⟩
    have hc := congrArg (fun p : (Fin (n + 1) → ℂ) × Direction => p.1 (Fin.last n)) h
    simpa [firstChart, secondChart] using hc.symm
  · rintro ⟨hb, rfl, rfl⟩
    apply Prod.ext
    · funext i
      change a * b ^ i.val = a * b ^ n * (b⁻¹) ^ (n - i.val)
      have hn : n = i.val + (n - i.val) := by have := i.isLt; omega
      nth_rw 2 [hn]
      rw [pow_add, ← mul_assoc, mul_assoc (a * b ^ i.val), ← mul_pow, mul_inv_cancel₀ hb,
        one_pow, mul_one]
    · exact direction_eq_iff.mpr (by simp [hb])

theorem chart_transition_inverse (n : ℕ) {a b c d : ℂ} :
    firstChart n a b = secondChart n c d ↔ d ≠ 0 ∧ b = d⁻¹ ∧ a = c * d ^ n := by
  rw [chart_transition]
  constructor
  · rintro ⟨hb, rfl, rfl⟩
    refine ⟨inv_ne_zero hb, (inv_inv b).symm, ?_⟩
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hb, one_pow, mul_one]
  · rintro ⟨hd, rfl, rfl⟩
    refine ⟨inv_ne_zero hd, (inv_inv d).symm, ?_⟩
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hd, one_pow, mul_one]

/-- Pull the original monomial tuple back along the first plane blow-up
chart, with no restriction on the transverse coordinate. -/
theorem veronese_plane_chartX (n : ℕ) (s b : ℂ) (i : Fin (n + 1)) :
    eval ![(PlaneBlowup.chartX s b).x, (PlaneBlowup.chartX s b).y] (veronese n i) =
      (firstChart n (s ^ n) b).1 i := by
  simp only [veronese, PlaneBlowup.chartX, firstChart, map_mul, map_pow, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]

theorem veronese_plane_chartY (n : ℕ) (d t : ℂ) (i : Fin (n + 1)) :
    eval ![(PlaneBlowup.chartY d t).x, (PlaneBlowup.chartY d t).y] (veronese n i) =
      (secondChart n (t ^ n) d).1 i := by
  simp only [veronese, PlaneBlowup.chartY, secondChart, map_mul, map_pow, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt), mul_comm]

theorem polynomial_plane_chartX (n : ℕ) (i : Fin (n + 1)) :
    aeval PlaneBlowup.projectionX (veronese n i) = transverse n (firstProjection n i) := by
  simp only [veronese, firstProjection, transverse, PlaneBlowup.projectionX, map_mul, map_pow,
    aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]

/-- The coefficient of the transverse coordinate at exponent k, as a
polynomial in the direction coordinate. -/
noncomputable def transverseCoefficient (k : ℕ) : Polynomials 2 →ₗ[ℂ] Polynomials 1 :=
  ((Polynomial.lcoeff (Polynomials 1) k).restrictScalars ℂ).comp
    (finSuccEquiv ℂ 1).toLinearMap

/-- Order along the exceptional coordinate. Its finite value is used for
nonzero polynomials. -/
noncomputable def transverseOrder (P : Polynomials 2) : ℕ :=
  (finSuccEquiv ℂ 1 P).natTrailingDegree

private theorem transverse_as_expand (n : ℕ) (P : Polynomials 2) :
    finSuccEquiv ℂ 1 (transverse n P) =
      Polynomial.expand (Polynomials 1) n (finSuccEquiv ℂ 1 P) := by
  let E := (finSuccEquiv ℂ 1).toAlgHom
  let A := (Polynomial.expand (Polynomials 1) n).restrictScalars ℂ
  have he : E.comp (transverse n) = A.comp E := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change finSuccEquiv ℂ 1 (aeval ![X 0 ^ n, X 1] (X 0)) =
        Polynomial.expand (Polynomials 1) n (finSuccEquiv ℂ 1 (X 0))
      rw [aeval_X]
      change finSuccEquiv ℂ 1 (X 0 ^ n) = _
      rw [map_pow, finSuccEquiv_X_zero, Polynomial.expand_X]
    · change finSuccEquiv ℂ 1 (aeval ![X 0 ^ n, X 1] (X 1)) =
        Polynomial.expand (Polynomials 1) n (finSuccEquiv ℂ 1 (X 1))
      rw [aeval_X]
      change finSuccEquiv ℂ 1 (X (Fin.succ (0 : Fin 1))) = _
      change _ = Polynomial.expand (Polynomials 1) n (finSuccEquiv ℂ 1 (X (Fin.succ (0 : Fin 1))))
      rw [finSuccEquiv_X_succ, Polynomial.expand_C]
  exact DFunLike.congr_fun he P

theorem coefficient_transverse {n : ℕ} (hn : 0 < n) (P : Polynomials 2) (k : ℕ) :
    transverseCoefficient (n * k) (transverse n P) = transverseCoefficient k P := by
  change (finSuccEquiv ℂ 1 (transverse n P)).coeff (n * k) = (finSuccEquiv ℂ 1 P).coeff k
  rw [transverse_as_expand, Polynomial.coeff_expand_mul' hn]

theorem coefficient_transverse_of_not_dvd {n j : ℕ} (hn : 0 < n) (h : ¬ n ∣ j)
    (P : Polynomials 2) : transverseCoefficient j (transverse n P) = 0 := by
  change (finSuccEquiv ℂ 1 (transverse n P)).coeff j = 0
  rw [transverse_as_expand, Polynomial.coeff_expand hn, ite_eq_right h]

theorem order_transverse {n : ℕ} (hn : 0 < n) {P : Polynomials 2} (hP : P ≠ 0) :
    transverseOrder (transverse n P) = n * transverseOrder P := by
  unfold transverseOrder
  rw [transverse_as_expand]
  let f := finSuccEquiv ℂ 1 P
  let g := Polynomial.expand (Polynomials 1) n f
  have hf : f ≠ 0 := fun h => hP ((finSuccEquiv ℂ 1).injective (h.trans (map_zero _).symm))
  have hcoeff : g.coeff (n * f.natTrailingDegree) ≠ 0 := by
    change (Polynomial.expand _ n f).coeff (n * f.natTrailingDegree) ≠ 0
    rwa [Polynomial.coeff_expand_mul' hn, Polynomial.coeff_natTrailingDegree_ne_zero]
  apply le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hcoeff)
  apply Polynomial.le_natTrailingDegree (fun hg => hcoeff (by simp [hg]))
  intro j hj
  change (Polynomial.expand _ n f).coeff j = 0
  by_cases hd : n ∣ j
  · obtain ⟨k, rfl⟩ := hd
    rw [Polynomial.coeff_expand_mul' hn]
    exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (Nat.lt_of_mul_lt_mul_left hj)
  · rw [Polynomial.coeff_expand hn, ite_eq_right hd]

/-- Compatible chart polynomials transport the entire transverse coefficient
by the transition weight, evaluated at reciprocal direction parameters. -/
theorem coefficient_on_overlap (n k : ℕ) {F G : Polynomials 2}
    (h : ∀ a b : ℂ, b ≠ 0 → eval ![a, b] F = eval ![a * b ^ n, b⁻¹] G)
    {b : ℂ} (hb : b ≠ 0) :
    eval (fun _ => b) (transverseCoefficient k F) =
      (b ^ n) ^ k * eval (fun _ => b⁻¹) (transverseCoefficient k G) := by
  let f := (finSuccEquiv ℂ 1 F).map (eval (fun _ => b))
  let g := (finSuccEquiv ℂ 1 G).map (eval (fun _ => b⁻¹))
  have he : f = g.comp (Polynomial.C (b ^ n) * Polynomial.X) := by
    apply Polynomial.funext
    intro a
    have hx (a b : ℂ) (P : Polynomials 2) :
        ((finSuccEquiv ℂ 1 P).map (eval (fun _ => b))).eval a = eval ![a, b] P := by
      have hj : (Fin.cases a (fun _ : Fin 1 => b)) = ![a, b] := by
        funext i
        fin_cases i <;> rfl
      rw [← hj]
      exact (MvPolynomial.eval_eq_eval_mv_eval' (fun _ : Fin 1 => b) a P).symm
    change ((finSuccEquiv ℂ 1 F).map (eval (fun _ => b))).eval a = _
    rw [hx, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm]
    exact (h a b hb).trans (hx _ _ G).symm
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff k) he
  change f.coeff k = (g.comp (Polynomial.C (b ^ n) * Polynomial.X)).coeff k at hc
  rw [Polynomial.comp_C_mul_X_coeff] at hc
  simpa [f, g, transverseCoefficient, mul_comm] using hc

theorem coefficient_vanishes_on_overlap (n k : ℕ) {F G : Polynomials 2}
    (h : ∀ a b : ℂ, b ≠ 0 → eval ![a, b] F = eval ![a * b ^ n, b⁻¹] G) :
    transverseCoefficient k F = 0 ↔ transverseCoefficient k G = 0 := by
  have hconst (z : Fin 1 → ℂ) : (fun _ : Fin 1 => z 0) = z := by
    funext i
    fin_cases i
    rfl
  constructor
  · intro hF
    apply PlaneBlowup.polynomial_eq_off_coordinate 0
    intro z hz
    have hc := coefficient_on_overlap n k h (inv_ne_zero hz)
    rw [hF, map_zero, inv_inv, hconst] at hc
    have hpow := pow_ne_zero k (pow_ne_zero n (inv_ne_zero hz))
    rw [map_zero]
    exact (mul_eq_zero.mp hc.symm).resolve_left hpow
  · intro hG
    apply PlaneBlowup.polynomial_eq_off_coordinate 0
    intro z hz
    have hc := coefficient_on_overlap n k h hz
    rw [hG, map_zero, mul_zero, hconst] at hc
    rwa [map_zero]

theorem order_on_overlap (n : ℕ) {F G : Polynomials 2} (hF : F ≠ 0) (hG : G ≠ 0)
    (h : ∀ a b : ℂ, b ≠ 0 → eval ![a, b] F = eval ![a * b ^ n, b⁻¹] G) :
    transverseOrder F = transverseOrder G := by
  have hlead {P : Polynomials 2} (hp : P ≠ 0) :
      transverseCoefficient (transverseOrder P) P ≠ 0 := by
    change (finSuccEquiv ℂ 1 P).coeff ((finSuccEquiv ℂ 1 P).natTrailingDegree) ≠ 0
    rw [Polynomial.coeff_natTrailingDegree_ne_zero]
    exact fun he => hp ((finSuccEquiv ℂ 1).injective (he.trans (map_zero _).symm))
  apply le_antisymm
  · apply Polynomial.natTrailingDegree_le_of_ne_zero
    exact fun he => hlead hG ((coefficient_vanishes_on_overlap n _ h).mp he)
  · apply Polynomial.natTrailingDegree_le_of_ne_zero
    exact fun he => hlead hF ((coefficient_vanishes_on_overlap n _ h).mpr he)

theorem order_firstProjection (n : ℕ) (i : Fin (n + 1)) :
    transverseOrder (firstProjection n i) = 1 := by
  unfold transverseOrder firstProjection
  rw [map_mul, map_pow, finSuccEquiv_X_zero]
  change (Polynomial.X * finSuccEquiv ℂ 1 (X (Fin.succ (0 : Fin 1))) ^ i.val).natTrailingDegree = _
  rw [finSuccEquiv_X_succ, ← Polynomial.C_pow, mul_comm]
  have h : (Polynomial.C ((X (0 : Fin 1) : Polynomials 1) ^ i.val)) ≠ 0 :=
    fun he => (pow_ne_zero _ (X_ne_zero (0 : Fin 1))) (Polynomial.C_eq_zero.mp he)
  rw [Polynomial.natTrailingDegree_mul h Polynomial.X_ne_zero, Polynomial.natTrailingDegree_C,
    Polynomial.natTrailingDegree_X, zero_add]

theorem coefficient_firstProjection (n : ℕ) (i : Fin (n + 1)) :
    transverseCoefficient 1 (firstProjection n i) = X (0 : Fin 1) ^ i.val := by
  change (finSuccEquiv ℂ 1 (X 0 * X 1 ^ i.val)).coeff 1 = _
  rw [map_mul, map_pow, finSuccEquiv_X_zero]
  change (Polynomial.X * finSuccEquiv ℂ 1 (X (Fin.succ (0 : Fin 1))) ^ i.val).coeff 1 = _
  rw [finSuccEquiv_X_succ, ← Polynomial.C_pow, mul_comm, Polynomial.coeff_C_mul_X, ite_eq_left rfl]

theorem order_lifted_firstProjection {n : ℕ} (hn : 0 < n) (i : Fin (n + 1)) :
    transverseOrder (transverse n (firstProjection n i)) = n := by
  have h : firstProjection n i ≠ 0 := mul_ne_zero (X_ne_zero _) (pow_ne_zero _ (X_ne_zero _))
  rw [order_transverse hn h, order_firstProjection, mul_one]

/-- A common transverse coefficient can give several independent output
directions, even though every output has the same transverse order. -/
theorem leading_coefficient_lower [Fintype ι] [Nonempty ι] (p : TupleProgram 2 t ι)
    {n k : ℕ} (hn : 0 < n) (hnk : 1 < n * k) (F : ι → Polynomials 2)
    (hp : ∀ i, p.output i = transverse n (F i))
    (hi : LinearIndependent ℂ (fun i => transverseCoefficient k (F i))) :
    Fintype.card ι + (Nat.clog 2 (n * k) - 1) ≤ t := by
  have h := card_le_products_sub_prefix p (transverseCoefficient (n * k))
    (Nat.clog 2 (n * k) - 1) (fun f hdeg => by
      change (finSuccEquiv ℂ 1 f).coeff (n * k) = 0
      by_contra hne
      have hle := totalDegree_coeff_finSuccEquiv_add_le f (n * k) hne
      have hlt := hdeg.trans_lt (Nat.pow_pred_clog_lt_self 2 hnk)
      omega) (by
        have he (i : ι) : transverseCoefficient (n * k) (p.output i) =
            transverseCoefficient k (F i) := by rw [hp, coefficient_transverse hn]
        simpa only [he] using hi)
  have hc := Fintype.card_pos (α := ι)
  omega

/-- All these outputs have order n, yet their distinct coefficient
directions contribute separately to the product lower bound. -/
theorem firstProjection_lifted_lower {n : ℕ} (hn : 1 < n)
    (p : TupleProgram 2 t (Fin (n + 1)))
    (hp : ∀ i, p.output i = transverse n (firstProjection n i)) :
    n + Nat.clog 2 n ≤ t := by
  have hinj : Function.Injective (fun i : Fin (n + 1) => Finsupp.single (0 : Fin 1) i.val) := by
    intro i j h
    apply Fin.ext
    simpa using congrArg (fun e : Fin 1 →₀ ℕ => e 0) h
  have hi : LinearIndependent ℂ (fun i => transverseCoefficient 1 (firstProjection n i)) := by
    simp only [coefficient_firstProjection, X_pow_eq_monomial]
    simpa only [Function.comp_def, coe_basisMonomials] using
      (basisMonomials (Fin 1) ℂ).linearIndependent.comp _ hinj
  have h := leading_coefficient_lower p (k := 1) (zero_lt_one.trans hn)
    (by simpa using hn) (firstProjection n) hp hi
  have hpos := Nat.clog_pos (b := 2) (by decide) hn
  rw [Fintype.card_fin, mul_one] at h
  omega

end Incidence.WeightedChart
