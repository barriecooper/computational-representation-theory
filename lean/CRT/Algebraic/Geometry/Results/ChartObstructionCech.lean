module

public import CRT.Algebraic.Deformation.Ramification
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace Incidence.ChartObstruction

noncomputable section

/-- Finite Laurent coefficients in the first chart's direction coordinate. -/
abbrev LaurentRow := ℤ →₀ ℂ

def reflectExponent (w : ℕ) : ℤ ≃ ℤ where
  toFun i := -(w : ℤ) - i
  invFun i := -(w : ℤ) - i
  left_inv i := by dsimp; omega
  right_inv i := by dsimp; omega

/-- Express the second Laurent row in the first frame by reciprocal substitution
and multiplication by the inverse transition weight. -/
def transport (w : ℕ) : LaurentRow ≃ₗ[ℂ] LaurentRow :=
  Finsupp.mapDomain.linearEquiv ℂ ℂ (reflectExponent w)

@[simp] theorem transport_apply (w : ℕ) (p : LaurentRow) (i : ℤ) :
    transport w p i = p (-(w : ℤ) - i) :=
  Finsupp.mapDomain_equiv_apply p i

def natExponent : ℕ → ℤ := Nat.cast

theorem natExponent_injective : Function.Injective natExponent := by
  intro i j h
  change (i : ℤ) = j at h
  exact_mod_cast h

def polynomialCoefficients : Polynomial ℂ ≃ₗ[ℂ] (ℕ →₀ ℂ) where
  toFun p := (p : AddMonoidAlgebra ℂ ℕ).coeff
  invFun f := AddMonoidAlgebra.ofCoeff f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The regular polynomials of the first chart, included in the overlap. -/
def firstRow : Polynomial ℂ →ₗ[ℂ] LaurentRow :=
  (Finsupp.lmapDomain ℂ ℂ natExponent).comp polynomialCoefficients.toLinearMap

/-- Regular polynomials of the second chart, expressed in the first frame. -/
def secondRow (w : ℕ) : Polynomial ℂ →ₗ[ℂ] LaurentRow :=
  (transport w).toLinearMap.comp firstRow

@[simp] theorem firstRow_nat (p : Polynomial ℂ) (i : ℕ) :
    firstRow p (i : ℤ) = p.coeff i :=
  Finsupp.mapDomain_apply_of_injective natExponent_injective (polynomialCoefficients p) i

theorem firstRow_neg (p : Polynomial ℂ) {i : ℤ} (hi : i < 0) :
    firstRow p i = 0 := by
  change Finsupp.mapDomain natExponent (polynomialCoefficients p) i = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨j, hj⟩
  change (j : ℤ) = i at hj
  omega

@[simp] theorem secondRow_apply (w : ℕ) (p : Polynomial ℂ) (i : ℤ) :
    secondRow w p i = firstRow p (-(w : ℤ) - i) :=
  transport_apply w _ i

/-- The two-chart Čech map on a row of weight negative w, in the first frame. -/
def rowDifference (w : ℕ) : Polynomial ℂ × Polynomial ℂ →ₗ[ℂ] LaurentRow :=
  (firstRow.comp (LinearMap.fst ℂ _ _)) - ((secondRow w).comp (LinearMap.snd ℂ _ _))

@[simp] theorem rowDifference_apply (w : ℕ) (p : Polynomial ℂ × Polynomial ℂ) (i : ℤ) :
    rowDifference w p i = firstRow p.1 i - secondRow w p.2 i := rfl

theorem rowDifference_injective {w : ℕ} (hw : 0 < w) :
    Function.Injective (rowDifference w) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  apply Prod.ext
  · ext i
    have h := DFunLike.congr_fun hp (i : ℤ)
    simp only [rowDifference_apply, firstRow_nat, secondRow_apply, Finsupp.zero_apply] at h
    rw [firstRow_neg _ (by omega), sub_zero] at h
    simpa using h
  · ext i
    have h := DFunLike.congr_fun hp (-(w : ℤ) - (i : ℤ))
    simp only [rowDifference_apply, secondRow_apply, Finsupp.zero_apply] at h
    rw [firstRow_neg _ (by omega), show -(w : ℤ) - (-(w : ℤ) - (i : ℤ)) = i by omega,
      firstRow_nat, zero_sub, neg_eq_zero] at h
    simpa using h

def gapExponent (w : ℕ) (i : Fin (w - 1)) : ℤ := -(i.val : ℤ) - 1

theorem gapExponent_injective (w : ℕ) : Function.Injective (gapExponent w) := by
  intro i j h
  apply Fin.ext
  simp only [gapExponent] at h
  omega

/-- Read the coefficients of the powers -1 through -(w-1). -/
noncomputable def gap (w : ℕ) : LaurentRow →ₗ[ℂ] (Fin (w - 1) → ℂ) :=
  (Finsupp.linearEquivFunOnFinite ℂ ℂ _).toLinearMap.comp
    (Finsupp.lcomapDomain (gapExponent w) (gapExponent_injective w))

@[simp] theorem gap_apply (w : ℕ) (p : LaurentRow) (i : Fin (w - 1)) :
    gap w p i = p (gapExponent w i) := rfl

theorem gap_surjective (w : ℕ) : Function.Surjective (gap w) := by
  intro f
  let g := (Finsupp.linearEquivFunOnFinite ℂ ℂ _).symm f
  refine ⟨Finsupp.mapDomain (gapExponent w) g, ?_⟩
  funext i
  rw [gap_apply, Finsupp.mapDomain_apply_of_injective (gapExponent_injective w)]
  exact congrFun ((Finsupp.linearEquivFunOnFinite ℂ ℂ _).apply_symm_apply f) i

private def regularPart (f : LaurentRow) : Polynomial ℂ :=
  polynomialCoefficients.symm (Finsupp.lcomapDomain (R := ℂ) natExponent natExponent_injective f)

@[simp] private theorem regularPart_coeff (f : LaurentRow) (i : ℕ) :
    (regularPart f).coeff i = f (i : ℤ) := rfl

/-- Exactness identifies the overlap quotient with the missing Laurent powers. -/
theorem range_rowDifference {w : ℕ} (hw : 0 < w) :
    LinearMap.range (rowDifference w) = LinearMap.ker (gap w) := by
  ext f
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨p, rfl⟩
    funext i
    have hi := i.isLt
    simp only [gap_apply, rowDifference_apply, secondRow_apply, gapExponent, Pi.zero_apply]
    rw [firstRow_neg _ (by omega), firstRow_neg _ (by omega), sub_zero]
  · intro h
    refine ⟨(regularPart f, regularPart (transport w (-f))), ?_⟩
    ext i
    rw [rowDifference_apply, secondRow_apply]
    by_cases hi : 0 ≤ i
    · rw [← Int.toNat_of_nonneg hi, firstRow_nat, regularPart_coeff, Int.toNat_of_nonneg hi]
      rw [firstRow_neg _ (by omega), sub_zero]
    · by_cases hj : 0 ≤ -(w : ℤ) - i
      · rw [firstRow_neg _ (by omega), ← Int.toNat_of_nonneg hj, firstRow_nat,
          regularPart_coeff, Int.toNat_of_nonneg hj, transport_apply,
          show -(w : ℤ) - (-(w : ℤ) - i) = i by omega, Finsupp.neg_apply, zero_sub, neg_neg]
      · let j : Fin (w - 1) := ⟨(-i - 1).toNat, by omega⟩
        have he : gapExponent w j = i := by dsimp [gapExponent, j]; omega
        have hz := congrFun h j
        rw [gap_apply, he, Pi.zero_apply] at hz
        rw [firstRow_neg _ (by omega), firstRow_neg _ (by omega), sub_zero, hz]

open MvPolynomial MELMultivariateFiltration ProductWitnessTangent

/-- The local transverse quotient by geometric input lifts. -/
abbrev LocalObstruction (n : ℕ) :=
  Polynomials 2 ⧸ LinearMap.range (inputJacobian X (WeightedChart.transverse n (X 0)))

/-- The previous local obstruction quotient with each direction row written
as an ordinary polynomial in the direction coordinate. -/
def localRows {n : ℕ} (hn : 0 < n) :
    LocalObstruction n ≃ₗ[ℂ] (Fin (n - 1) → Polynomial ℂ) :=
  (transverseObstructionEquiv hn).trans
    (LinearEquiv.piCongrRight fun _ => (uniqueAlgEquiv ℂ (Fin 1)).toLinearEquiv)

@[simp] theorem localRows_mk {n : ℕ} (hn : 0 < n) (f : Polynomials 2) (j : Fin (n - 1)) :
    localRows hn (Submodule.Quotient.mk f) j =
      uniqueAlgEquiv ℂ (Fin 1) (WeightedChart.transverseCoefficient j.val f) := by
  change uniqueAlgEquiv ℂ (Fin 1) ((transverseObstructionEquiv hn (Submodule.Quotient.mk f)) j) = _
  rw [transverseObstructionEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

private theorem weight_positive (n : ℕ) (j : Fin (n - 1)) : 0 < n - j.val := by
  have := j.isLt
  omega

/-- The difference of local obstruction sections on the overlap, row by row. -/
def cechDifference (n : ℕ) :
    (Fin (n - 1) → Polynomial ℂ × Polynomial ℂ) →ₗ[ℂ] (Fin (n - 1) → LaurentRow) :=
  LinearMap.pi fun j => (rowDifference (n - j.val)).comp (LinearMap.proj j)

/-- All compatible polynomial obstruction section pairs are zero. -/
theorem cechDifference_injective (n : ℕ) : Function.Injective (cechDifference n) := by
  intro p q h
  funext j
  exact rowDifference_injective (weight_positive n j) (congrFun h j)

/-- The surviving powers in all transverse rows. -/
def cechGap (n : ℕ) : (Fin (n - 1) → LaurentRow) →ₗ[ℂ]
    ((j : Fin (n - 1)) → Fin (n - j.val - 1) → ℂ) :=
  LinearMap.pi fun j => (gap (n - j.val)).comp (LinearMap.proj j)

theorem cechGap_surjective (n : ℕ) : Function.Surjective (cechGap n) := by
  intro f
  choose p hp using fun j => gap_surjective (n - j.val) (f j)
  exact ⟨p, funext hp⟩

theorem range_cechDifference (n : ℕ) :
    LinearMap.range (cechDifference n) = LinearMap.ker (cechGap n) := by
  ext f
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨p, rfl⟩
    funext j
    have h : rowDifference (n - j.val) (p j) ∈ LinearMap.range (rowDifference (n - j.val)) :=
      ⟨p j, rfl⟩
    rw [range_rowDifference (weight_positive n j), LinearMap.mem_ker] at h
    exact h
  · intro h
    have hrow (j : Fin (n - 1)) :
        f j ∈ LinearMap.range (rowDifference (n - j.val)) := by
      rw [range_rowDifference (weight_positive n j), LinearMap.mem_ker]
      exact congrFun h j
    choose p hp using hrow
    exact ⟨p, funext hp⟩

/-- The finite-dimensional quotient is coordinatized by the omitted powers,
one coordinate for each transverse index and each gap power in that row. -/
def cechQuotientEquiv (n : ℕ) :
    ((Fin (n - 1) → LaurentRow) ⧸ LinearMap.range (cechDifference n)) ≃ₗ[ℂ]
      ((j : Fin (n - 1)) → Fin (n - j.val - 1) → ℂ) :=
  (Submodule.quotEquivOfEq _ _ (range_cechDifference n)).trans
    ((cechGap n).quotKerEquivOfSurjective (cechGap_surjective n))

theorem cechQuotient_finrank (n : ℕ) :
    Module.finrank ℂ ((Fin (n - 1) → LaurentRow) ⧸ LinearMap.range (cechDifference n)) =
      n * (n - 1) / 2 := by
  rw [(cechQuotientEquiv n).finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_pi, Fintype.card_fin]
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    calc
      (∑ j : Fin k, (k + 1 - j.val - 1)) = ∑ j : Fin k, (j.val + 1) := by
        rw [← (Fin.revPerm : Equiv.Perm (Fin k)).sum_comp] <;> try simp only [Finset.coe_univ, Set.subset_univ]
        apply Finset.sum_congr rfl
        intro j _
        simp only [Fin.revPerm_apply, Fin.val_rev]
        have := j.isLt
        omega
      _ = (k + 1) * k / 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i + 1)]
        have h := Finset.sum_range_succ' (fun i : ℕ => i) k
        simp only [add_zero] at h
        rw [← h, Finset.sum_range_id, Nat.add_sub_cancel]

theorem gap_two (f : LaurentRow) : gap 2 f 0 = f (-1) := rfl

theorem cechQuotient_finrank_one :
    Module.finrank ℂ ((Fin (1 - 1) → LaurentRow) ⧸ LinearMap.range (cechDifference 1)) = 0 := by
  rw [cechQuotient_finrank]

theorem cechQuotient_finrank_two :
    Module.finrank ℂ ((Fin (2 - 1) → LaurentRow) ⧸ LinearMap.range (cechDifference 2)) = 1 := by
  rw [cechQuotient_finrank]

end

end Incidence.ChartObstruction
