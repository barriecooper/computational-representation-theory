module

public import Incidence.IntrinsicCost
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace Incidence
open Set Complex
open scoped ENat Topology

/-- A coordinate section of the exponential span over a subset of the punctured
plane. The logarithm is existential and is allowed to use any holomorphic branch. -/
def HasLogSection (U : Set ℂ) : Prop :=
  ∃ l : ℂ → ℂ, DifferentiableOn ℂ l U ∧ EqOn (exp ∘ l) id U

theorem local_log_section {z : ℂ} (hz : z ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ U ⊆ {0}ᶜ ∧ HasLogSection U := by
  let U := (fun w : ℂ => w / z) ⁻¹' slitPlane
  have ho : IsOpen U := isOpen_slitPlane.preimage (continuous_id.div_const z)
  refine ⟨U, ho, ?_, ?_, ?_⟩
  · change z / z ∈ slitPlane
    simp [div_self hz, one_mem_slitPlane]
  · intro w hw
    have h := slitPlane_ne_zero hw
    exact fun hzero => h (by simp [show w = 0 from hzero])
  · refine ⟨fun w => log z + log (w / z), ?_, ?_⟩
    · intro w hw
      exact ((analyticAt_const.add ((analyticAt_id.div_const (c := z)).clog hw)).differentiableAt).differentiableWithinAt
    · intro w hw
      change exp (log z + log (w / z)) = w
      rw [exp_add, exp_log hz, exp_log (slitPlane_ne_zero hw)]
      field_simp

abbrev punctured : Set ℂ := {0}ᶜ

theorem punctured_open : IsOpen punctured := isClosed_singleton.isOpen_compl

theorem punctured_one : (1 : ℂ) ∈ punctured := one_ne_zero

/-- Differentiate a relational logarithm, using only its equation on the open. -/
theorem log_mul_deriv {U : Set ℂ} {l g : ℂ → ℂ} {x b : ℂ}
    (ho : IsOpen U) (hx : x ∈ U) (hl : DifferentiableAt ℂ l x)
    (he : EqOn (exp ∘ l) g U) (hg : HasDerivAt g b x) :
    g x * deriv l x = b := by
  have h := (Complex.hasDerivAt_exp (l x)).comp x hl.hasDerivAt
  have he' : exp ∘ l =ᶠ[𝓝 x] g := Filter.mem_of_superset (ho.mem_nhds hx) he
  have hh : exp (l x) = g x := he hx
  simpa only [hh] using (h.congr_of_eventuallyEq he'.symm).unique hg

/-- On a punctured open, a logarithm of a monomial has logarithmic derivative
given by the monomial exponent. -/
theorem log_monomial_deriv {U : Set ℂ} {c z : ℂ} {k : ℕ} {l : ℂ → ℂ}
    (ho : IsOpen U) (hz : z ∈ U) (hnz : z ≠ 0)
    (hl : DifferentiableAt ℂ l z) (he : EqOn (exp ∘ l) (fun x => c * x ^ k) U) :
    HasDerivAt l ((k : ℂ) / z) z := by
  have hc : c ≠ 0 := by
    intro hc
    have hh : exp (l z) = c * z ^ k := he hz
    simp [hc, exp_ne_zero] at hh
  have hm := log_mul_deriv ho hz hl he ((hasDerivAt_pow k z).const_mul c)
  have hd : deriv l z = (k : ℂ) / z := by
    apply (eq_div_iff hnz).2
    have ha := congrArg (fun y : ℂ => y * z) hm
    have hp : (↑k : ℂ) * z ^ (k - 1) * z = ↑k * z ^ k := by
      cases k with
      | zero => simp
      | succ k => simp [pow_succ, mul_assoc]
    rw [show c * z ^ k * deriv l z * z = c * z ^ k * (deriv l z * z) by ring,
      mul_assoc c (↑k * z ^ (k - 1)) z, hp] at ha
    apply mul_left_cancel₀ (mul_ne_zero hc (pow_ne_zero k hnz))
    calc
      c * z ^ k * (deriv l z * z) = c * (↑k * z ^ k) := ha
      _ = c * z ^ k * ↑k := by ring
  simpa only [hd] using hl.hasDerivAt

/-- A full centered circle obstructs a relational logarithm of a positive
power, even when the rest of the punctured plane is absent. -/
theorem log_monomial_exponent_zero_of_circle {U : Set ℂ} (ho : IsOpen U) {R : ℝ}
    (hR : 0 < R) (hcircle : ∀ t, circleMap 0 R t ∈ U)
    {c : ℂ} {k : ℕ} {l : ℂ → ℂ} (hl : DifferentiableOn ℂ l U)
    (he : EqOn (exp ∘ l) (fun x => c * x ^ k) U) : k = 0 := by
  by_contra hk
  have hpath (t : ℝ) : HasDerivAt (l ∘ circleMap 0 R) ((k : ℂ) * I) t := by
    have hn : circleMap 0 R t ≠ 0 := by
      intro h
      have hn := norm_circleMap_zero R t
      rw [h, norm_zero, abs_of_pos hR] at hn
      exact hR.ne' hn.symm
    have hU := hcircle t
    have hd := log_monomial_deriv ho hU hn
      ((hl _ hU).differentiableAt (ho.mem_nhds hU)) he
    have h := hd.scomp t (hasDerivAt_circleMap 0 R t)
    convert h using 1
    simp only [smul_eq_mul]
    field_simp
  have hperiod : circleMap 0 R (2 * Real.pi) = circleMap 0 R 0 := by
    simp [circleMap_zero, Complex.exp_mul_I]
  have hi : IntervalIntegrable (fun _ : ℝ => (k : ℂ) * I) MeasureTheory.volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hpath t) hi
  rw [intervalIntegral.integral_const] at h
  have hzero : ((2 * Real.pi : ℝ) : ℂ) * ((k : ℂ) * I) = 0 := by
    simpa [Function.comp_apply, hperiod, Algebra.smul_def] using h
  exact (mul_ne_zero (by exact_mod_cast (mul_pos (by norm_num) Real.pi_pos).ne')
    (mul_ne_zero (by exact_mod_cast hk) I_ne_zero)) hzero

/-- A nonzero winding monomial admits no holomorphic logarithm on the punctured plane. -/
theorem log_monomial_exponent_zero {c : ℂ} {k : ℕ} {l : ℂ → ℂ}
    (hl : DifferentiableOn ℂ l punctured)
    (he : EqOn (exp ∘ l) (fun x => c * x ^ k) punctured) : k = 0 := by
  apply log_monomial_exponent_zero_of_circle punctured_open (R := 1) zero_lt_one _ hl he
  intro t
  change circleMap 0 1 t ≠ 0
  intro h
  have hn := norm_circleMap_zero 1 t
  rw [h, norm_zero, abs_one] at hn
  norm_num at hn

theorem no_global_log_section : ¬ HasLogSection ({0}ᶜ : Set ℂ) := by
  rintro ⟨l, hl, he⟩
  have hk := log_monomial_exponent_zero (c := 1) (k := 1) hl (fun x hx => by simpa using he hx)
  omega

/-- Coordinate sections with holomorphic lifts on an open domain. -/
def IsHolomorphicSection (p : ℂ → ℂ) (U : Set ℂ) (s : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ s U ∧ EqOn (p ∘ s) id U

theorem IsHolomorphicSection.restrict {p s : ℂ → ℂ} {U V : Set ℂ}
    (h : IsHolomorphicSection p U s) (hVU : V ⊆ U) : IsHolomorphicSection p V s :=
  ⟨h.1.mono hVU, fun _ hx => h.2 (hVU hx)⟩

theorem IsHolomorphicSection.transport {p b q c h s : ℂ → ℂ} {U : Set ℂ}
    (hs : IsHolomorphicSection p U s) (hh : DifferentiableOn ℂ h (s '' U))
    (hp : q ∘ h = p) (hb : c ∘ h = b) :
    IsHolomorphicSection q U (h ∘ s) ∧ c ∘ (h ∘ s) = b ∘ s := by
  refine ⟨⟨hh.comp hs.1 (mapsTo_image _ _), ?_⟩, congrArg (fun g => g ∘ s) hb⟩
  intro x hx
  exact (congrFun hp (s x)).trans (hs.2 hx)

theorem glue_holomorphic_sections {ι : Type*} {p : ℂ → ℂ}
    (D : ι → Set ℂ) (s : ι → ℂ → ℂ)
    (ho : ∀ i, IsOpen (D i)) (hs : ∀ i, IsHolomorphicSection p (D i) (s i))
    (agree : ∀ i j, EqOn (s i) (s j) (D i ∩ D j)) :
    ∃ t, IsHolomorphicSection p (⋃ i, D i) t ∧ (∀ i, EqOn t (s i) (D i)) ∧
      ∀ u, (∀ i, EqOn u (s i) (D i)) → EqOn u t (⋃ i, D i) := by
  classical
  let t (x : ℂ) := if hx : ∃ i, x ∈ D i then s (Classical.choose hx) x else 0
  have ht (i : ι) : EqOn t (s i) (D i) := by
    intro x hx
    have he : ∃ j, x ∈ D j := ⟨i, hx⟩
    exact (dite_eq_left he).trans (agree _ _ ⟨Classical.choose_spec he, hx⟩)
  refine ⟨t, ⟨?_, ?_⟩, ht, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hn := (ho i).mem_nhds hi
    have he : t =ᶠ[𝓝 x] s i := Filter.mem_of_superset hn (ht i)
    exact (((hs i).1 x hi).differentiableAt hn |>.congr_of_eventuallyEq he).differentiableWithinAt
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (congrArg p (ht i hi)).trans ((hs i).2 hi)
  · intro u hu x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (hu i hi).trans (ht i hi).symm

theorem glue_directed_holomorphic_sections {ι : Type*} {p : ℂ → ℂ}
    (D : ι → Set ℂ) (s : ι → ℂ → ℂ)
    (ho : ∀ i, IsOpen (D i)) (hs : ∀ i, IsHolomorphicSection p (D i) (s i))
    (directed : ∀ i j, ∃ k, D i ⊆ D k ∧ D j ⊆ D k ∧
      EqOn (s i) (s k) (D i) ∧ EqOn (s j) (s k) (D j)) :
    ∃ t, IsHolomorphicSection p (⋃ i, D i) t ∧ ∀ i, EqOn t (s i) (D i) := by
  have agree (i j : ι) : EqOn (s i) (s j) (D i ∩ D j) := by
    obtain ⟨_, _, _, hi, hj⟩ := directed i j
    exact fun _ hx => (hi hx.1).trans (hj hx.2).symm
  obtain ⟨t, ht, he, _⟩ := glue_holomorphic_sections D s ho hs agree
  exact ⟨t, ht, he⟩

/-- The identity coordinate represents the identity observation globally. -/
theorem identity_section (U : Set ℂ) : IsHolomorphicSection id U id :=
  ⟨differentiableOn_id, fun _ _ => rfl⟩

theorem no_compatible_log_cover {ι : Type*} (D : ι → Set ℂ) (s : ι → ℂ → ℂ)
    (ho : ∀ i, IsOpen (D i)) (hs : ∀ i, IsHolomorphicSection exp (D i) (s i))
    (cover : (⋃ i, D i) = ({0}ᶜ : Set ℂ)) :
    ¬ ∀ i j, EqOn (s i) (s j) (D i ∩ D j) := by
  intro h
  obtain ⟨t, ht, _⟩ := glue_holomorphic_sections D s ho hs h
  rw [cover] at ht
  exact no_global_log_section ⟨t, ht⟩

/-- The two approved templates with their stored gate counts. -/
inductive LogIdentityTemplate
  | logExp
  | threeIdentities
  | directIdentity

/-- The wire is available only when explicitly admitted. -/
def logIdentityClass (wire : Bool) : WitnessClass ℂ ℂ where
  Template := LogIdentityTemplate
  cost
    | .logExp => 2
    | .threeIdentities => 3
    | .directIdentity => 0
  realizes t U f := EqOn id f U ∧
    match t with
    | .logExp => HasLogSection U
    | .threeIdentities => True
    | .directIdentity => wire = true
  restrict hUV h := ⟨fun _ hx => h.1 (hUV hx), by
    rename_i t _ _ _
    cases t with
    | logExp =>
      obtain ⟨l, hl, he⟩ := h.2
      exact ⟨l, hl.mono hUV, fun _ hx => he (hUV hx)⟩
    | threeIdentities | directIdentity => exact h.2⟩
  congr he h := ⟨fun _ hx => (h.1 hx).trans (he hx), h.2⟩

theorem logIdentity_pointCost {x : ℂ} (hx : x ≠ 0) :
    (logIdentityClass false).pointCost ({0}ᶜ : Set ℂ) id x = 2 := by
  apply le_antisymm
  · obtain ⟨U, ho, hm, hs, hl⟩ := local_log_section hx
    exact ((logIdentityClass false).pointCost_le_iff (n := 2)).mpr
      ⟨⟨U, ho, hm, hs⟩, .logExp, ⟨fun _ _ => rfl, hl⟩, le_rfl⟩
  · have h : ¬ (logIdentityClass false).pointCost ({0}ᶜ : Set ℂ) id x ≤ (1 : ℕ∞) := by
      intro h
      obtain ⟨_, t, ht, hc⟩ := ((logIdentityClass false).pointCost_le_iff (n := 1)).mp h
      cases t <;> simp [logIdentityClass] at hc ht
    exact Order.add_one_le_of_lt (lt_of_not_ge h)

theorem logIdentity_globalCost :
    (logIdentityClass false).intrinsic ({0}ᶜ : Set ℂ) id = 3 := by
  apply le_antisymm
  · exact ((logIdentityClass false).intrinsic_le_iff (n := 3)).mpr
      ⟨.threeIdentities, ⟨fun _ _ => rfl, trivial⟩, le_rfl⟩
  · have h : ¬ (logIdentityClass false).intrinsic ({0}ᶜ : Set ℂ) id ≤ (2 : ℕ∞) := by
      intro h
      obtain ⟨t, ht, hc⟩ := ((logIdentityClass false).intrinsic_le_iff (n := 2)).mp h
      cases t with
      | logExp => exact no_global_log_section ht.2
      | threeIdentities => simp [logIdentityClass] at hc
      | directIdentity => simp [logIdentityClass] at ht
    exact Order.add_one_le_of_lt (lt_of_not_ge h)

theorem puncturedPlane_connected : IsConnected ({0}ᶜ : Set ℂ) :=
  isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0

theorem logIdentity_localCost :
    (logIdentityClass false).localCost ({0}ᶜ : Set ℂ) id = 2 := by
  apply le_antisymm
  · exact iSup_le fun x => (logIdentity_pointCost x.property).le
  · let x : ({0}ᶜ : Set ℂ) := ⟨1, one_ne_zero⟩
    exact (logIdentity_pointCost x.property).ge.trans
      (le_iSup (fun y : ({0}ᶜ : Set ℂ) => (logIdentityClass false).pointCost _ id y.val) x)

theorem logIdentity_wireCost (U : Set ℂ) :
    (logIdentityClass true).intrinsic U id = 0 := by
  apply le_antisymm _ bot_le
  exact ((logIdentityClass true).intrinsic_le_iff (n := 0)).mpr
    ⟨.directIdentity, ⟨fun _ _ => rfl, rfl⟩, le_rfl⟩

end Incidence
