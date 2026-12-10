module

public import CRT.Algebraic.Deformation.Lifting.Descent
public import CRT.Algebraic.Geometry.Results.ChartObstructionGluing

@[expose] public section

namespace Incidence.ChartObstruction

open MELMultivariateFiltration MvPolynomial

/-- The full chart derivative on the overlap has no state kernel when
the transverse coordinate is nonzero in the coefficient domain. -/
theorem powerTangent_injective_of_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {n : Nat} (hn : (n : R) ≠ 0) {a : R} (ha : a ≠ 0) :
    Function.Injective (fun u : R × R => powerTangent n a u.1 u.2) := by
  intro u v h
  apply Prod.ext
  · have h₁ := congrArg Prod.fst h
    change (n : R) * a ^ (n - 1) * u.1 = (n : R) * a ^ (n - 1) * v.1 at h₁
    exact mul_left_cancel₀ (mul_ne_zero hn (pow_ne_zero _ ha)) h₁
  · have hs := congrArg Prod.snd h
    exact hs

/-- Compatible full targets lift compatibly in the Laurent overlap.
The right data in this comparison have already been pulled back as ring
elements. The tangent transition still acts on both their components. -/
theorem actual_lifts_match_on_overlap {n : Nat} (hn : 0 < n)
    (u v g h : Overlap × Overlap)
    (left : powerTangent n Polynomial.X u.1 u.2 = g)
    (right : powerTangent n
      (transition 1 (Polynomial.X : Overlap) (Polynomial.C (directionPower 1))
         (Polynomial.C (directionPower (-1)))).1 v.1 v.2 = h)
    (compatible : transitionTangent n ((Polynomial.X : Overlap) ^ n)
      (Polynomial.C (directionPower 1)) (Polynomial.C (directionPower (-1))) g.1 g.2 = h) :
    transitionTangent 1 (Polynomial.X : Overlap) (Polynomial.C (directionPower 1))
      (Polynomial.C (directionPower (-1))) u.1 u.2 = v := by
  have hb : (Polynomial.C (directionPower 1) : Overlap) ≠ 0 := by
    intro h
    have he := direction_inverse
    rw [h, zero_mul] at he
    exact zero_ne_one he
  have ha : (transition 1 (Polynomial.X : Overlap) (Polynomial.C (directionPower 1))
       (Polynomial.C (directionPower (-1)))).1 ≠ 0 := by
    simpa [transition] using mul_ne_zero (Polynomial.X_ne_zero : (Polynomial.X : Overlap) ≠ 0) hb
  have hn' : (n : Overlap) ≠ 0 := by
    intro h
    have h₁ := congrArg (fun p : Overlap => (p.coeff 0).coeff 0) h
    have hz : (n : ℂ) = 0 := by
      change ((n : Overlap).coeff 0).coeff 0 = 0 at h₁
      rw [← map_natCast Polynomial.C, Polynomial.coeff_C_zero] at h₁
      simpa using h₁
    exact (Nat.cast_ne_zero.mpr hn.ne') hz
  apply powerTangent_injective_of_ne_zero hn' ha
  dsimp only
  rw [transition_tangent_square hn, right]
  change transitionTangent n ((Polynomial.X : Overlap) ^ n)
    (Polynomial.C (directionPower 1)) (Polynomial.C (directionPower (-1)))
    (powerTangent n Polynomial.X u.1 u.2).1 (powerTangent n Polynomial.X u.1 u.2).2 = h
  rw [left, compatible]

theorem chartPolynomial_X_zero : chartPolynomial (X 0) = Polynomial.X := by
  simp [chartPolynomial, finSuccEquiv_X_zero]

theorem pullSecond_X : pullSecond (Polynomial.X : Overlap) =
    (transition 1 (Polynomial.X : Overlap) (Polynomial.C (directionPower 1))
      (Polynomial.C (directionPower (-1)))).1 := by
  change Polynomial.eval₂ _ _ Polynomial.X = _
  rw [Polynomial.eval₂_X]
  simp only [transition, pow_one]
  exact mul_comm _ _

def mapPair {A B : Type*} (f : A → B) (p : A × A) : B × B := (f p.1, f p.2)

theorem powerTangent_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (n : Nat) (a : A) (u : A × A) :
    mapPair f (powerTangent n a u.1 u.2) = powerTangent n (f a) (f u.1) (f u.2) := by
  simp [mapPair, powerTangent]

/-- Apply the full overlap calculation to the actual regular chart data.
Only full target compatibility is imposed here. Agreement solely of the
truncated obstruction rows does not supply that hypothesis. -/
theorem regular_chart_lifts_match {n : Nat} (hn : 0 < n)
    (u v g h : Polynomials 2 × Polynomials 2)
    (left : powerTangent n (X 0) u.1 u.2 = g)
    (right : powerTangent n (X 0) v.1 v.2 = h)
    (compatible : transitionTangent n ((Polynomial.X : Overlap) ^ n)
      (Polynomial.C (directionPower 1)) (Polynomial.C (directionPower (-1)))
      (chartPolynomial g.1) (chartPolynomial g.2) = mapPair (pullSecond.comp chartPolynomial) h) :
    transitionTangent 1 (Polynomial.X : Overlap) (Polynomial.C (directionPower 1))
      (Polynomial.C (directionPower (-1))) (chartPolynomial u.1) (chartPolynomial u.2) =
        mapPair (pullSecond.comp chartPolynomial) v := by
  apply actual_lifts_match_on_overlap hn (mapPair chartPolynomial u)
    (mapPair (pullSecond.comp chartPolynomial) v) (mapPair chartPolynomial g)
    (mapPair (pullSecond.comp chartPolynomial) h) _ _ compatible
  · have hl := congrArg (mapPair chartPolynomial) left
    rw [powerTangent_map, chartPolynomial_X_zero] at hl
    exact hl
  · have hr := congrArg (mapPair (pullSecond.comp chartPolynomial)) right
    rw [powerTangent_map, RingHom.comp_apply, chartPolynomial_X_zero, pullSecond_X] at hr
    exact hr

/-- The numerical exceptional fibre does have a transverse state kernel. -/
theorem exceptional_kernel {n : Nat} (hn : 1 < n) (u : ℂ) :
    powerTangent n (0 : ℂ) u 0 = (0, 0) := by
  simp [powerTangent, zero_pow (by omega : n - 1 ≠ 0)]

section LaurentComparison

open Linearized TwoChart


/-- Read the Laurent row in the overlap state kernel. -/
noncomputable def laurentOverlapEquiv : LinearMap.ker (laurentControl ℂ).overlap ≃ₗ[ℂ] LaurentRow where
  toFun v := v.val.2
  invFun f := ⟨(0, f), rfl⟩
  left_inv v := Subtype.ext (Prod.ext (LinearMap.mem_ker.mp v.property).symm rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem supported_zero {S : Set ℤ} (f : laurentSupported ℂ S) {n : ℤ} (hn : n ∉ S) :
    f.val n = 0 :=
  LinearMap.mem_ker.mp ((iInf_le (fun j : {j : ℤ // j ∉ S} =>
    LinearMap.ker (Finsupp.lapply (R := ℂ) j.val)) ⟨n, hn⟩) f.property)

theorem supported_mem {S : Set ℤ} {f : LaurentRow} (h : ∀ n ∉ S, f n = 0) :
    f ∈ laurentSupported ℂ S := by
  change f ∈ ⨅ n : {n : ℤ // n ∉ S}, LinearMap.ker (Finsupp.lapply n.val)
  exact (Submodule.mem_iInf _).mpr fun n => LinearMap.mem_ker.mpr (h n.val n.property)

/-- The ordinary polynomial rows give actual chart kernel states. -/
noncomputable def laurentKernelRows :
    (Polynomial ℂ × Polynomial ℂ) →ₗ[ℂ] LinearMap.ker (laurentControl ℂ).left × LinearMap.ker (laurentControl ℂ).right :=
  (((0 : Polynomial ℂ →ₗ[ℂ] ℂ).prod (firstRow.codRestrict _ fun p =>
      supported_mem fun _ hn => firstRow_neg p (by exact lt_of_not_ge hn))).codRestrict _ fun _ =>
    LinearMap.mem_ker.mpr rfl).prodMap
    (((0 : Polynomial ℂ →ₗ[ℂ] ℂ).prod ((secondRow 2).codRestrict _ fun p =>
      supported_mem fun n hn => by
        rw [secondRow_apply]
        apply firstRow_neg
        change ¬ n ≤ -2 at hn
        omega)).codRestrict _ fun _ => LinearMap.mem_ker.mpr rfl)

theorem laurent_kernel_square :
    laurentOverlapEquiv.toLinearMap.comp ((laurentControl ℂ).kernelDifference.comp laurentKernelRows) =
      rowDifference 2 := by
  apply LinearMap.ext
  intro p
  ext n
  change Finsupp.single (-1 : ℤ) (0 : ℂ) n + firstRow p.1 n - secondRow 2 p.2 n = _
  simp

noncomputable def laurentGap : LinearMap.ker (laurentControl ℂ).overlap →ₗ[ℂ] (Fin (2 - 1) → ℂ) :=
  (gap 2).comp laurentOverlapEquiv.toLinearMap

theorem range_laurentKernelDifference :
    LinearMap.range (laurentControl ℂ).kernelDifference = LinearMap.ker laurentGap := by
  ext f
  constructor
  · rintro ⟨k, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    have hi : gapExponent 2 i = -1 := by
      have h := i.isLt
      change i.val < 1 at h
      unfold gapExponent
      omega
    change gap 2 (laurentOverlapEquiv ((laurentControl ℂ).kernelDifference k)) i = 0
    rw [gap_apply, hi]
    change (Finsupp.single (-1 : ℤ) k.1.val.1 + k.1.val.2.val - k.2.val.2.val) (-1) = 0
    have h0 : k.1.val.1 = 0 := LinearMap.mem_ker.mp k.1.property
    simp [h0, supported_zero k.1.val.2 (show (-1 : ℤ) ∉ {n | 0 ≤ n} by decide),
      supported_zero k.2.val.2 (show (-1 : ℤ) ∉ {n | n ≤ -2} by decide)]
  · intro hf
    have hg : laurentOverlapEquiv f ∈ LinearMap.ker (gap 2) := hf
    rw [← range_rowDifference (w := 2) (by decide)] at hg
    obtain ⟨p, hp⟩ := hg
    refine ⟨laurentKernelRows p, laurentOverlapEquiv.injective ?_⟩
    rw [← hp]
    exact LinearMap.congr_fun laurent_kernel_square p

/-- The actual Laurent obstruction quotient has exactly the weight-two gap row. -/
noncomputable def laurentObstructionEquiv :
    (LinearMap.ker (laurentControl ℂ).overlap ⧸ LinearMap.range (laurentControl ℂ).kernelDifference) ≃ₗ[ℂ]
      (Fin (2 - 1) → ℂ) :=
  (Submodule.quotEquivOfEq _ _ range_laurentKernelDifference).trans
    (laurentGap.quotKerEquivOfSurjective
      (show Function.Surjective laurentGap from
        (gap_surjective 2).comp laurentOverlapEquiv.surjective))

theorem laurent_constant_class (c : ℂ) :
    laurentObstructionEquiv ((laurentControl ℂ).differenceClass (g₁ := c) (g₂ := c) rfl
      ⟨(c, 0), rfl⟩ ⟨(c, 0), rfl⟩) = fun _ => c := by
  change laurentObstructionEquiv (Submodule.Quotient.mk _) = _
  unfold laurentObstructionEquiv
  rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  funext i
  have hi : gapExponent 2 i = -1 := by
    have h := i.isLt
    change i.val < 1 at h
    unfold gapExponent
    omega
  rw [laurentGap, LinearMap.comp_apply]
  rw [gap_apply, hi]
  change ((Finsupp.single (-1 : ℤ) c + 0 - 0 : LaurentRow) (-1)) = c
  simp

theorem laurent_connecting_constant (c : ℂ) :
    ∃ h : (c, c) ∈ LinearMap.range (laurentControl ℂ).localTargets,
      laurentObstructionEquiv ((laurentControl ℂ).connecting ⟨(c, c), h⟩) = fun _ => c := by
  obtain ⟨h, he⟩ := connecting_eq_differenceClass (laurentControl ℂ) (g₁ := c) (g₂ := c)
    rfl ⟨(c, 0), rfl⟩ ⟨(c, 0), rfl⟩
  exact ⟨h, by rw [he, laurent_constant_class]⟩

/-- Place the actual overlap state kernel in the sole truncated target row
for the powered degree-two chart. -/
noncomputable def laurentToTruncatedOverlap :
    LinearMap.ker (laurentControl ℂ).overlap →ₗ[ℂ] (Fin (2 - 1) → LaurentRow) :=
  LinearMap.pi fun _ => laurentOverlapEquiv.toLinearMap

theorem laurent_truncated_square (p : Polynomial ℂ × Polynomial ℂ) :
    laurentToTruncatedOverlap ((laurentControl ℂ).kernelDifference (laurentKernelRows p)) =
      cechDifference 2 (fun _ => p) := by
  funext j
  have hj : j.val = 0 := by have h := j.isLt; omega
  change laurentOverlapEquiv ((laurentControl ℂ).kernelDifference (laurentKernelRows p)) =
    rowDifference (2 - j.val) p
  rw [hj, Nat.sub_zero]
  exact LinearMap.congr_fun laurent_kernel_square p

theorem laurentToTruncated_maps_range :
    LinearMap.range (laurentControl ℂ).kernelDifference ≤
      (LinearMap.range (cechDifference 2)).comap laurentToTruncatedOverlap := by
  rw [range_laurentKernelDifference, range_cechDifference]
  intro f hf
  apply LinearMap.mem_ker.mpr
  funext j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  exact LinearMap.mem_ker.mp hf

/-- The comparison descends to the truncated target obstruction quotient. -/
noncomputable def laurentToTruncatedObstruction :
    (LinearMap.ker (laurentControl ℂ).overlap ⧸
      LinearMap.range (laurentControl ℂ).kernelDifference) →ₗ[ℂ]
    ((Fin (2 - 1) → LaurentRow) ⧸ LinearMap.range (cechDifference 2)) :=
  (LinearMap.range (laurentControl ℂ).kernelDifference).mapQ
    (LinearMap.range (cechDifference 2)) laurentToTruncatedOverlap laurentToTruncated_maps_range

theorem laurent_truncated_gap
    (x : LinearMap.ker (laurentControl ℂ).overlap ⧸
      LinearMap.range (laurentControl ℂ).kernelDifference) :
    cechQuotientEquiv 2 (laurentToTruncatedObstruction x) 0 = laurentObstructionEquiv x := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change cechQuotientEquiv 2 (Submodule.Quotient.mk (laurentToTruncatedOverlap f)) 0 =
    laurentObstructionEquiv (Submodule.Quotient.mk f)
  unfold cechQuotientEquiv laurentObstructionEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

theorem laurentToTruncatedObstruction_injective :
    Function.Injective laurentToTruncatedObstruction := by
  intro x y h
  apply laurentObstructionEquiv.injective
  rw [← laurent_truncated_gap x, ← laurent_truncated_gap y, h]

end LaurentComparison

end Incidence.ChartObstruction
