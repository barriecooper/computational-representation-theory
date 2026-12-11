module

public import CRT.Examples.Complexity.Escape
public import CRT.Complexity.ProductBudgets
public import CRT.Algebraic.Deformation.Lifting.QuadraticRank
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace CRT.Escape.Examples

open Set Filter
open scoped ENat

def natObservation (n : ℕ) : OnePoint ℕ := n

theorem natObservation_embedding : Topology.IsOpenEmbedding natObservation :=
  OnePoint.isOpenEmbedding_coe

theorem onePoint_closedTail_coe_iff (r : ℕ → ℕ) (n k : ℕ) :
    natObservation n ∈ closedTail natObservation r k ↔ k < r n := by
  constructor
  · intro h
    let V : Set (OnePoint ℕ) := natObservation '' {n}
    have ho : IsOpen V := OnePoint.isOpen_image_coe.mpr (isOpen_discrete _)
    obtain ⟨x, hx, hr⟩ := (mem_closedTail_iff _ _ _ _).mp h V ho (mem_image_of_mem _ rfl)
    obtain ⟨_, hm, hx⟩ := hx
    have he := natObservation_embedding.injective hx
    have hm' : _ = n := hm
    rw [← he, hm'] at hr
    exact hr
  · exact fun h => subset_closure (mem_image_of_mem _ h)

theorem onePoint_locus_eq (r : ℕ → ℕ) (hr : ∀ k, ∃ n, k < r n) :
    locus natObservation r = {OnePoint.infty} := by
  have hs : locus natObservation r ⊆ {OnePoint.infty} := by
    intro p hp
    induction p using OnePoint.rec with
    | infty => rfl
    | coe n =>
      exact (Nat.lt_irrefl _ ((onePoint_closedTail_coe_iff r n (r n)).mp
        (mem_iInter.mp hp (r n)))).elim
  obtain ⟨p, hp⟩ := (locus_nonempty_iff natObservation r).mpr hr
  have he : p = OnePoint.infty := hs hp
  subst p
  exact Subset.antisymm hs (singleton_subset_iff.mpr hp)

/-- The finite-point profile recovers the rank exactly. The point at
infinity records whether the cofinite neighbourhoods have a uniform bound. -/
theorem onePoint_localRank_coe (r : ℕ → ℕ) (n : ℕ) :
    localRank natObservation r (natObservation n) = (r n : ℕ∞) := by
  have h (k : ℕ) : localRank natObservation r (natObservation n) ≤ (k : ℕ∞) ↔ r n ≤ k := by
    rw [localRank_le_iff, onePoint_closedTail_coe_iff, not_lt]
  apply le_antisymm ((h _).mpr le_rfl)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) ((h _).mpr le_rfl))
  rw [← hk]
  exact_mod_cast (h k).mp hk.ge

theorem onePoint_localRank_infty (r : ℕ → ℕ) (hr : ∀ k, ∃ n, k < r n) :
    localRank natObservation r OnePoint.infty = ⊤ := by
  rw [localRank_eq_top_iff, onePoint_locus_eq r hr]
  rfl

theorem growth_same_locus :
    locus natObservation id = locus natObservation (fun n => n ^ 2) ∧
      locus natObservation id = locus natObservation (fun n => 2 ^ n) := by
  rw [onePoint_locus_eq id unbounded_nat,
    onePoint_locus_eq (fun n => n ^ 2) (fun k => ⟨k+1, by nlinarith⟩),
    onePoint_locus_eq (fun n => 2 ^ n) (fun k => ⟨k, Nat.lt_two_pow_self⟩)]
  exact ⟨rfl, rfl⟩

theorem growth_distinct_closedTails :
    closedTail natObservation id 3 ≠ closedTail natObservation (fun n => n ^ 2) 3 ∧
    closedTail natObservation (fun n => n ^ 2) 8 ≠
      closedTail natObservation (fun n => 2 ^ n) 8 := by
  constructor <;> intro h
  · have hm := (onePoint_closedTail_coe_iff (fun n => n ^ 2) 3 3).mpr (by decide)
    rw [← h] at hm
    exact (Nat.lt_irrefl 3) ((onePoint_closedTail_coe_iff id 3 3).mp hm)
  · have hm := (onePoint_closedTail_coe_iff (fun n => n ^ 2) 3 8).mpr (by decide)
    rw [h] at hm
    exact (Nat.lt_irrefl 8) ((onePoint_closedTail_coe_iff (fun n => 2 ^ n) 3 8).mp hm)

theorem growth_controls_both_ways :
    Controls (id : ℕ → ℕ) (fun n => n ^ 2) id ∧
      Controls (fun n : ℕ => n ^ 2) id id ∧
      Controls (id : ℕ → ℕ) (fun n => 2 ^ n) id ∧
      Controls (fun n : ℕ => 2 ^ n) id id := by
  refine ⟨fun k => ⟨k, fun n h => ?_⟩, ?_, ?_, ?_⟩
  · change k < n at h
    change k < n ^ 2
    nlinarith
  · exact fun k => ⟨k ^ 2, fun n h =>
      lt_of_not_ge (fun hn => not_lt_of_ge (Nat.pow_le_pow_left hn 2) h)⟩
  · exact fun k => ⟨k, fun n h => h.trans Nat.lt_two_pow_self⟩
  · exact fun k => ⟨2 ^ k, fun n h =>
      lt_of_not_ge (fun hn => not_lt_of_ge (Nat.pow_le_pow_right (by decide) hn) h)⟩

/-- A shifted polynomial bound is allowed, including its value at zero.
The negative control uses the pinned polynomial-versus-exponential theorem. -/
theorem exponential_not_polynomial :
    ¬ ∃ C d : ℕ, ∀ n : ℕ, 2 ^ n ≤ C * (n + 1) ^ d := by
  rintro ⟨C, d, h⟩
  let D : ℝ := (C : ℝ) * 2 ^ d
  have hD : 0 ≤ D := by positivity
  have ha := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d
    (show (1 : ℝ) < 2 by norm_num)).bound (show 0 < 1 / (D + 1) by positivity)
  obtain ⟨n, hn, hlt⟩ := ((eventually_ge_atTop (1 : ℕ)).and ha).exists
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcast : (2 : ℝ) ^ n ≤ C * ((n : ℝ) + 1) ^ d := by exact_mod_cast h n
  have hb : (2 : ℝ) ^ n ≤ D * (n : ℝ) ^ d := by
    calc
      _ ≤ (C : ℝ) * ((n : ℝ) + 1) ^ d := hcast
      _ ≤ (C : ℝ) * (2 * (n : ℝ)) ^ d := by
        gcongr
        linarith
      _ = _ := by rw [mul_pow, ← mul_assoc]
  have hn0 : 0 ≤ (n : ℝ) ^ d := by positivity
  have htwo : 0 < (2 : ℝ) ^ n := by positivity
  rw [Real.norm_of_nonneg hn0, Real.norm_of_nonneg htwo.le, div_mul_eq_mul_div] at hlt
  have hc := (le_div_iff₀ (show 0 < D + 1 by positivity)).mp hlt
  nlinarith

theorem no_polynomial_control_exponential_linear :
    ¬ PolynomialControl (fun n : ℕ => 2 ^ n) id id :=
  exponential_not_polynomial

theorem no_polynomial_control_exponential_square :
    ¬ PolynomialControl (fun n : ℕ => 2 ^ n) (fun n => n ^ 2) id := by
  intro h
  have hsq : PolynomialControl (fun n : ℕ => n ^ 2) id id :=
    ⟨1, 2, fun n => by simpa using (Nat.pow_le_pow_left (Nat.le_succ n) 2)⟩
  exact no_polynomial_control_exponential_linear (h.comp hsq)

section Diagonal

open Incidence.ProductWitnessTangent Incidence.ProjectiveProductPrograms
open Incidence.MELMultivariateArithmetic Incidence.MELMultivariateFiltration

/-- The actual family is in the disjoint union of finite-dimensional attainable
output spaces. Its index is recovered from the input arity. -/
noncomputable def diagonalOutput (n : ℕ) : Σ r, AttainableOutput r Unit :=
  ⟨n + n, ⟨fun _ => diagonalQuadratic (n + n), by
    obtain ⟨p, hp⟩ := (diagonalQuadratic_even_optimal n).1
    exact ⟨n, p, funext fun u => by cases u; exact hp⟩⟩⟩

theorem diagonalOutput_minimum (n : ℕ) : (diagonalOutput n).2.minimum = n := by
  apply le_antisymm
  · apply ((diagonalOutput n).2.minimum_le_iff n).mpr
    obtain ⟨p, hp⟩ := (diagonalQuadratic_even_optimal n).1
    exact ⟨p, funext fun u => by cases u; exact hp⟩
  · obtain ⟨p, hp⟩ := (diagonalOutput n).2.minimum_mem
    exact (diagonalQuadratic_even_optimal n).2 ⟨p, congrFun hp ()⟩

def DiagonalFamily := ↥(range diagonalOutput)

noncomputable def diagonalFamilyElement (n : ℕ) : DiagonalFamily :=
  ⟨diagonalOutput n, mem_range_self n⟩

def diagonalIndex (p : DiagonalFamily) : ℕ := p.val.1 / 2

theorem diagonalIndex_element (n : ℕ) : diagonalIndex (diagonalFamilyElement n) = n := by
  change (n + n) / 2 = n
  omega

theorem diagonalIndex_injective : Function.Injective diagonalIndex := by
  rintro ⟨_, ⟨m, rfl⟩⟩ ⟨_, ⟨n, rfl⟩⟩ h
  change diagonalIndex (diagonalFamilyElement m) = diagonalIndex (diagonalFamilyElement n) at h
  rw [diagonalIndex_element, diagonalIndex_element] at h
  subst n
  rfl

noncomputable def diagonalIntrinsic (p : DiagonalFamily) : ℕ := p.val.2.minimum

theorem diagonalIntrinsic_eq_index (p : DiagonalFamily) :
    diagonalIntrinsic p = diagonalIndex p := by
  obtain ⟨_, ⟨n, rfl⟩⟩ := p
  exact (diagonalOutput_minimum n).trans (diagonalIndex_element n).symm

/-- The observation uses the topology of the discrete index, with one
point added at infinity. It does not identify polynomial coefficient spaces
of different input arities. -/
def diagonalObservation (p : DiagonalFamily) : OnePoint ℕ := natObservation (diagonalIndex p)

theorem diagonalObservation_denseRange : DenseRange diagonalObservation := by
  have hs : Function.Surjective diagonalIndex :=
    fun n => ⟨diagonalFamilyElement n, diagonalIndex_element n⟩
  exact OnePoint.denseRange_coe.comp hs.denseRange natObservation_embedding.continuous

theorem diagonalObservation_injective : Function.Injective diagonalObservation :=
  natObservation_embedding.injective.comp diagonalIndex_injective

theorem diagonal_intrinsic_escape : locus diagonalObservation diagonalIntrinsic = {OnePoint.infty} := by
  have hs : Function.Surjective diagonalIndex :=
    fun n => ⟨diagonalFamilyElement n, diagonalIndex_element n⟩
  have h : Controls diagonalIntrinsic id diagonalIndex ∧
      Controls ((id : ℕ → ℕ) ∘ diagonalIndex) diagonalIntrinsic id :=
    controls_of_exact_add 0 (fun p => (diagonalIntrinsic_eq_index p).symm)
  have he := image_locus_eq (i := diagonalObservation) (j := natObservation) (g := id) continuous_id (fun _ => rfl) hs h.1 h.2
  simpa only [Set.image_id, onePoint_locus_eq id unbounded_nat] using he

open MvPolynomial
open scoped Topology

/-- Diagonal square coefficients in a common countable array, padded by
zero beyond the original list of variables. The other coefficients of
every polynomial in this family vanish. -/
noncomputable def diagonalArray (p : DiagonalFamily) (j : ℕ) : ℂ :=
  if h : j < p.val.1 then (p.val.2.val ()).coeff (Finsupp.single ⟨j, h⟩ 2)
  else 0

theorem diagonalQuadratic_coeff (r : ℕ) (e : Fin r →₀ ℕ) :
    (diagonalQuadratic r).coeff e = ∑ j : Fin r, if Finsupp.single j 2 = e then 1 else 0 := by
  classical
  simp only [diagonalQuadratic, coeff_sum, X_pow_eq_monomial, coeff_monomial]

theorem diagonalArray_element (n j : ℕ) :
    diagonalArray (diagonalFamilyElement n) j = if j < n + n then 1 else 0 := by
  classical
  by_cases h : j < n + n
  · have h' : j < (diagonalFamilyElement n).val.1 := h
    rw [diagonalArray, dite_eq_left h', ite_eq_left h]
    change (diagonalQuadratic (n + n)).coeff (Finsupp.single ⟨j, h⟩ 2) = 1
    rw [diagonalQuadratic_coeff]
    simp [Finsupp.single_left_inj (by decide : (2 : ℕ) ≠ 0)]
  · have h' : ¬ j < (diagonalFamilyElement n).val.1 := h
    rw [diagonalArray, dite_eq_right h', ite_eq_right h]

theorem diagonalArray_tendsto :
    Tendsto (diagonalArray ∘ diagonalFamilyElement) atTop (𝓝 (fun _ => 1)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (j + 1)] with n hn
  change (1 : ℂ) = diagonalArray (diagonalFamilyElement n) j
  rw [diagonalArray_element, ite_eq_left (by omega)]

noncomputable def diagonalArrayExtension : C(OnePoint ℕ, ℕ → ℂ) :=
  OnePoint.continuousMapMkNat (diagonalArray ∘ diagonalFamilyElement) (fun _ => 1)
    diagonalArray_tendsto

theorem diagonalArrayExtension_commutes (p : DiagonalFamily) :
    diagonalArray p = diagonalArrayExtension (diagonalObservation p) := by
  obtain ⟨_, ⟨n, rfl⟩⟩ := p
  change diagonalArray (diagonalFamilyElement n) =
    diagonalArrayExtension (natObservation (diagonalIndex (diagonalFamilyElement n)))
  rw [diagonalIndex_element]
  rfl

theorem diagonalArrayExtension_injective : Function.Injective diagonalArrayExtension := by
  intro p q h
  cases p using OnePoint.rec <;> cases q using OnePoint.rec
  · rfl
  · rename_i n
    have he := congrFun h (n + n)
    change (1 : ℂ) = diagonalArray (diagonalFamilyElement n) (n + n) at he
    rw [diagonalArray_element, ite_eq_right (Nat.lt_irrefl _)] at he
    exact (one_ne_zero he).elim
  · rename_i n
    have he := congrFun h (n + n)
    change diagonalArray (diagonalFamilyElement n) (n + n) = (1 : ℂ) at he
    rw [diagonalArray_element, ite_eq_right (Nat.lt_irrefl _)] at he
    exact (zero_ne_one he).elim
  · rename_i m n
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · have he := congrFun h (m + m)
      change diagonalArray (diagonalFamilyElement m) (m + m) =
        diagonalArray (diagonalFamilyElement n) (m + m) at he
      rw [diagonalArray_element, diagonalArray_element, ite_eq_right (Nat.lt_irrefl _),
        ite_eq_left (by omega)] at he
      exact (zero_ne_one he).elim
    · rfl
    · have he := congrFun h (n + n)
      change diagonalArray (diagonalFamilyElement m) (n + n) =
        diagonalArray (diagonalFamilyElement n) (n + n) at he
      rw [diagonalArray_element, diagonalArray_element, ite_eq_left (by omega),
        ite_eq_right (Nat.lt_irrefl _)] at he
      exact (one_ne_zero he).elim

theorem diagonalArrayExtension_closedEmbedding :
    Topology.IsClosedEmbedding diagonalArrayExtension :=
  diagonalArrayExtension.continuous.isClosedEmbedding diagonalArrayExtension_injective

theorem diagonal_array_localRank (p : DiagonalFamily) :
    localRank diagonalArray diagonalIntrinsic (diagonalArray p) =
      localRank diagonalObservation diagonalIntrinsic (diagonalObservation p) := by
  have he : diagonalArray = diagonalArrayExtension ∘ diagonalObservation :=
    funext diagonalArrayExtension_commutes
  rw [he]
  exact localRank_closedEmbedding diagonalArrayExtension_closedEmbedding _ _ _

theorem diagonal_array_localRank_exact (p : DiagonalFamily) :
    localRank diagonalArray diagonalIntrinsic (diagonalArray p) = (diagonalIntrinsic p : ℕ∞) := by
  have ht (k : ℕ) : closedTail diagonalObservation diagonalIntrinsic k =
      closedTail natObservation id k := by
    apply congrArg closure
    ext q
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨diagonalIndex v, (diagonalIntrinsic_eq_index v) ▸ hv, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      refine ⟨diagonalFamilyElement n, ?_, ?_⟩
      · change k < diagonalIntrinsic (diagonalFamilyElement n)
        rwa [diagonalIntrinsic_eq_index, diagonalIndex_element]
      · change natObservation (diagonalIndex (diagonalFamilyElement n)) = natObservation n
        rw [diagonalIndex_element]
  rw [diagonal_array_localRank]
  calc
    _ = localRank natObservation id (diagonalObservation p) := by
      apply WithTop.eq_of_forall_le_coe_iff
      intro k
      change localRank diagonalObservation diagonalIntrinsic (diagonalObservation p) ≤ (k : ℕ∞) ↔
        localRank natObservation id (diagonalObservation p) ≤ (k : ℕ∞)
      rw [localRank_le_iff, localRank_le_iff, ht]
    _ = _ := by rw [diagonalObservation, onePoint_localRank_coe, diagonalIntrinsic_eq_index]; rfl

/-- In the actual padded coefficient arrays, the all-ones array is the
unique point approached by witnesses of arbitrarily large intrinsic cost. -/
theorem diagonal_array_intrinsic_escape :
    locus diagonalArray diagonalIntrinsic = {fun _ : ℕ => (1 : ℂ)} := by
  have he := image_locus_eq (i := diagonalObservation) (j := diagonalArray)
    diagonalArrayExtension.continuous diagonalArrayExtension_commutes Function.surjective_id
    (Controls.id diagonalIntrinsic) (Controls.id diagonalIntrinsic)
  rw [diagonal_intrinsic_escape, image_singleton] at he
  exact he.symm

end Diagonal

end CRT.Escape.Examples
