module

public import CRT.Analytic.MEL.MaximalDomains

@[expose] public section

namespace Incidence.MELMaximalExtensions

open Complex Set

/-- Agreement at a single point fixes a coordinate logarithm on a connected open. -/
theorem log_eqOn_of_eq {U : Set ℂ} (ho : IsOpen U) (hc : IsConnected U)
    {l t : ℂ → ℂ} (hl : IsHolomorphicSection exp U l) (ht : IsHolomorphicSection exp U t)
    {x : ℂ} (hx : x ∈ U) (he : l x = t x) : EqOn l t U := by
  have hd {f : ℂ → ℂ} (hf : IsHolomorphicSection exp U f) {z : ℂ} (hz : z ∈ U) :
      deriv f z = 1 / z := by
    have hne : z ≠ 0 := by
      have h : exp (f z) = z := hf.2 hz
      exact h ▸ exp_ne_zero _
    have hm : EqOn (exp ∘ f) (fun w => 1 * w ^ (1 : ℕ)) U := by
      intro w hw
      simpa using hf.2 hw
    simpa using (log_monomial_deriv ho hz hne
      ((hf.1 z hz).differentiableAt (ho.mem_nhds hz)) hm).deriv
  exact ho.eqOn_of_deriv_eq hc.isPreconnected hl.1 ht.1
    (fun z hz => (hd hl hz).trans (hd ht hz).symm) hx he

/-- The seed-normalized branches on U exist exactly at budget two. Any two
such branches agree on U, independently of their values off the domain. -/
theorem normalized_log_of_within_two {m : ℕ} (hm : 4 < m) {U₀ U : Set ℂ}
    (ho₀ : IsOpen U₀) (hc₀ : IsConnected U₀) (h1 : (1 : ℂ) ∈ U₀)
    {l₀ : ℂ → ℂ} (hl₀ : IsHolomorphicSection exp U₀ l₀)
    (ho : IsOpen U) (hc : IsConnected U) (hU : U ⊆ punctured) (hsub : U₀ ⊆ U)
    (hw : melClass.Within U (fun z => z ^ m) 2) :
    ∃ l, IsHolomorphicSection exp U l ∧ EqOn l l₀ U₀ ∧
      ∀ t, IsHolomorphicSection exp U t → EqOn t l₀ U₀ → EqOn t l U := by
  obtain ⟨l, hd, he⟩ := (mel_power_within_two_iff_log hm ho hc hU).mp hw
  let L := fun z => l z - l 1 + l₀ 1
  have hL : IsHolomorphicSection exp U L := by
    refine ⟨(hd.sub (differentiableOn_const _)).add (differentiableOn_const _), fun z hz => ?_⟩
    change exp (l z - l 1 + l₀ 1) = z
    rw [exp_add, exp_sub, show exp (l z) = z from he hz,
      show exp (l 1) = 1 from he (hsub h1), show exp (l₀ 1) = 1 from hl₀.2 h1]
    simp
  have hseed := log_eqOn_of_eq ho₀ hc₀ (hL.restrict hsub) hl₀ h1 (by simp [L])
  exact ⟨L, hL, hseed, fun t ht h => log_eqOn_of_eq ho hc ht hL (hsub h1)
    ((h h1).trans (hseed h1).symm)⟩

/-- Extension order for the branches normalized on the same seed. -/
theorem normalized_logs_restrict {U₀ U V : Set ℂ} (ho : IsOpen U) (hc : IsConnected U)
    (h1 : (1 : ℂ) ∈ U₀) (hseed : U₀ ⊆ U) (hUV : U ⊆ V) {l₀ l t : ℂ → ℂ}
    (hl : IsHolomorphicSection exp U l) (ht : IsHolomorphicSection exp V t)
    (hel : EqOn l l₀ U₀) (het : EqOn t l₀ U₀) : EqOn l t U :=
  log_eqOn_of_eq ho hc hl (ht.restrict hUV) (hseed h1) ((hel h1).trans (het h1).symm)

theorem logPowerAssignment_agrees {m : ℕ} (hm : m ≠ 0) {U V : Set ℂ} {l t : ℂ → ℂ}
    (hl : IsHolomorphicSection exp U l) (ht : IsHolomorphicSection exp V t)
    {W : Set ℂ} (he : EqOn l t W) :
    ∀ v, EqOn ((melLogPowerAssignment hm hl).value v) ((melLogPowerAssignment hm ht).value v) W := by
  rw [melLogPowerAssignment_value, melLogPowerAssignment_value]
  intro v
  fin_cases v
  · exact fun _ _ => rfl
  · exact he
  · exact fun _ _ => rfl

/-- A nonempty directed family in the fixed two-gate domain order admits a
union witness extending the normalized branches on every member. -/
theorem directed_union_within_two {ι : Type} [Nonempty ι] {m : ℕ} (hm : 4 < m)
    {U₀ : Set ℂ} (ho₀ : IsOpen U₀) (hc₀ : IsConnected U₀) (h1 : (1 : ℂ) ∈ U₀)
    {l₀ : ℂ → ℂ} (hl₀ : IsHolomorphicSection exp U₀ l₀)
    (D : ι → Set ℂ) (ho : ∀ i, IsOpen (D i)) (hc : ∀ i, IsConnected (D i))
    (hU : ∀ i, D i ⊆ punctured) (hseed : ∀ i, U₀ ⊆ D i)
    (hw : ∀ i, melClass.Within (D i) (fun z => z ^ m) 2)
    (hdir : Directed (· ⊆ ·) D) :
    IsOpen (⋃ i, D i) ∧ IsConnected (⋃ i, D i) ∧ (⋃ i, D i) ⊆ punctured ∧
      U₀ ⊆ (⋃ i, D i) ∧ melClass.Within (⋃ i, D i) (fun z => z ^ m) 2 ∧
      ∃ l, IsHolomorphicSection exp (⋃ i, D i) l ∧ EqOn l l₀ U₀ ∧
        ∀ i t, IsHolomorphicSection exp (D i) t → EqOn t l₀ U₀ → EqOn l t (D i) := by
  classical
  choose l hl hls huniq using fun i =>
    normalized_log_of_within_two hm ho₀ hc₀ h1 hl₀ (ho i) (hc i) (hU i) (hseed i) (hw i)
  obtain ⟨L, hL, hLa⟩ := glue_directed_holomorphic_sections D l ho hl (fun i j => by
    obtain ⟨k, hi, hj⟩ := hdir i j
    exact ⟨k, hi, hj,
      normalized_logs_restrict (ho i) (hc i) h1 (hseed i) hi (hl i) (hl k) (hls i) (hls k),
      normalized_logs_restrict (ho j) (hc j) h1 (hseed j) hj (hl j) (hl k) (hls j) (hls k)⟩)
  let i : ι := Classical.choice inferInstance
  have hconn := IsConnected.iUnion_of_reflTransGen hc (fun j k =>
    Relation.ReflTransGen.single ⟨1, hseed j h1, hseed k h1⟩)
  exact ⟨isOpen_iUnion ho, hconn, iUnion_subset hU, (hseed i).trans (subset_iUnion D i),
    mel_power_within_two_of_log (by omega) ⟨L, hL⟩,
    L, hL, fun _ hx => (hLa i (hseed i hx)).trans (hls i hx),
    fun j t ht he _ hx => (hLa j hx).trans ((huniq j t ht he hx).symm)⟩

def rotatedSlit (c : ℂ) : Set ℂ := (fun z => c * z) ⁻¹' slitPlane

noncomputable def rotatedLog (c : ℂ) (z : ℂ) : ℂ := log (c * z) - log c

theorem rotatedSlit_open (c : ℂ) : IsOpen (rotatedSlit c) :=
  isOpen_slitPlane.preimage (continuous_const_mul c)

theorem rotatedSlit_connected {c : ℂ} (hc : c ≠ 0) : IsConnected (rotatedSlit c) :=
  ((Homeomorph.mulLeft₀ c hc).isConnected_preimage).mpr principal_slit_connected

theorem rotatedSlit_subset (c : ℂ) : rotatedSlit c ⊆ punctured := by
  intro z hz hz₀
  change c * z ∈ slitPlane at hz
  simp [show z = 0 from hz₀] at hz

private theorem scale_log_section {U : Set ℂ} {l : ℂ → ℂ} (hl : IsHolomorphicSection exp U l)
    {c : ℂ} (hc : c ≠ 0) :
    IsHolomorphicSection exp ((fun z => c * z) ⁻¹' U) (fun z => l (c * z) - log c) := by
  refine ⟨(hl.1.comp (differentiableOn_id.const_mul c) (fun _ hz => hz)).sub
    (differentiableOn_const _), fun z hz => ?_⟩
  change exp (l (c * z) - log c) = z
  rw [exp_sub, show exp (l (c * z)) = c * z from hl.2 hz, exp_log hc]
  exact mul_div_cancel_left₀ z hc

theorem rotatedLog_section {c : ℂ} (hc : c ≠ 0) :
    IsHolomorphicSection exp (rotatedSlit c) (rotatedLog c) :=
  scale_log_section (l := log) ⟨fun _ hz =>
    (analyticAt_id.clog hz).differentiableAt.differentiableWithinAt,
    fun _ hz => exp_log (slitPlane_ne_zero hz)⟩ hc

theorem rotatedSlit_maximal_log {c : ℂ} (hc : c ≠ 0) {U : Set ℂ}
    (ho : IsOpen U) (hU : U ⊆ punctured) (hsub : rotatedSlit c ⊆ U)
    (hl : HasLogSection U) : U = rotatedSlit c := by
  obtain ⟨l, hdiff, he⟩ := hl
  let V := (fun z : ℂ => c⁻¹ * z) ⁻¹' U
  have hVo : IsOpen V := ho.preimage (continuous_const_mul _)
  have hVU : V ⊆ punctured := by
    intro z hz hz₀
    exact hU (show c⁻¹ * z ∈ U from hz) (by simp [show z = 0 from hz₀])
  have hsub' : slitPlane ⊆ V := by
    intro z hz
    apply hsub
    change c * (c⁻¹ * z) ∈ slitPlane
    simpa [← mul_assoc, mul_inv_cancel₀ hc] using hz
  have hv := slitPlane_maximal_log hVo hVU hsub'
    ⟨_, scale_log_section ⟨hdiff, he⟩ (inv_ne_zero hc)⟩
  apply Subset.antisymm _ hsub
  intro z hz
  have hz' : c * z ∈ V := by
    change c⁻¹ * (c * z) ∈ U
    simpa [← mul_assoc, inv_mul_cancel₀ hc] using hz
  change c * z ∈ slitPlane
  rw [← hv]
  exact hz'

abbrev upperCut := rotatedSlit I
abbrev lowerCut := rotatedSlit (-I)

def rightSeed : Set ℂ := {z | 0 < z.re}

theorem rightSeed_open : IsOpen rightSeed :=
  isOpen_lt continuous_const continuous_re

theorem rightSeed_connected : IsConnected rightSeed := by
  have hcv : Convex ℝ rightSeed := (convex_Ioi 0).linear_preimage reCLM.toLinearMap
  exact hcv.isConnected ⟨1, by simp [rightSeed]⟩

theorem rightSeed_upper : rightSeed ⊆ upperCut := by
  intro z hz
  apply mem_slitPlane_iff.mpr
  right
  simpa [mul_im] using (show 0 < z.re from hz).ne'

theorem rightSeed_lower : rightSeed ⊆ lowerCut := by
  intro z hz
  apply mem_slitPlane_iff.mpr
  right
  simpa [mul_im] using (show 0 < z.re from hz).ne'

theorem branches_agree_on_seed : EqOn (rotatedLog I) (rotatedLog (-I)) rightSeed :=
  log_eqOn_of_eq rightSeed_open rightSeed_connected
    ((rotatedLog_section I_ne_zero).restrict rightSeed_upper)
    ((rotatedLog_section (neg_ne_zero.mpr I_ne_zero)).restrict rightSeed_lower)
    (show (1 : ℂ) ∈ rightSeed by simp [rightSeed]) (by simp [rotatedLog])

theorem overlap_disagreement :
    (-1 : ℂ) ∈ upperCut ∩ lowerCut ∧ rotatedLog I (-1) ≠ rotatedLog (-I) (-1) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change I * (-1) ∈ slitPlane
    simp [mem_slitPlane_iff]
  · change -I * (-1) ∈ slitPlane
    simp [mem_slitPlane_iff]
  · intro h
    have hi := congrArg Complex.im h
    simp [rotatedLog, log_I, log_neg_I, mul_im] at hi
    linarith [Real.pi_pos]

theorem cut_union : upperCut ∪ lowerCut = punctured := by
  apply Subset.antisymm (union_subset (rotatedSlit_subset _) (rotatedSlit_subset _))
  intro z hz
  have h := mem_slitPlane_or_neg_mem_slitPlane (mul_ne_zero I_ne_zero (show z ≠ 0 from hz))
  simpa only [mem_union, rotatedSlit, mem_preimage, neg_mul] using h

theorem cuts_incomparable : ¬ upperCut ⊆ lowerCut ∧ ¬ lowerCut ⊆ upperCut := by
  have hI : I ∈ lowerCut ∧ I ∉ upperCut := by
    change -I * I ∈ slitPlane ∧ I * I ∉ slitPlane
    simp [I_mul_I, mem_slitPlane_iff]
  have hnI : -I ∈ upperCut ∧ -I ∉ lowerCut := by
    change I * -I ∈ slitPlane ∧ -I * -I ∉ slitPlane
    simp [I_mul_I, mem_slitPlane_iff]
  exact ⟨fun h => hnI.2 (h hnI.1), fun h => hI.2 (h hI.1)⟩

theorem rotatedSlit_maximal_two {m : ℕ} (hm : 4 < m) {c : ℂ} (hc : c ≠ 0) {U : Set ℂ}
    (ho : IsOpen U) (hconn : IsConnected U) (hU : U ⊆ punctured)
    (hsub : rotatedSlit c ⊆ U) (hw : melClass.Within U (fun z => z ^ m) 2) :
    U = rotatedSlit c :=
  rotatedSlit_maximal_log hc ho hU hsub ((mel_power_within_two_iff_log hm ho hconn hU).mp hw)

theorem rotatedSlit_within_two {m : ℕ} (hm : m ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    melClass.Within (rotatedSlit c) (fun z => z ^ m) 2 :=
  mel_power_within_two_of_log hm ⟨_, rotatedLog_section hc⟩

theorem cuts_no_common_upper {m : ℕ} (hm : 4 < m) {U : Set ℂ} (ho : IsOpen U)
    (hc : IsConnected U) (hU : U ⊆ punctured) (hu : upperCut ⊆ U) (hl : lowerCut ⊆ U) :
    ¬ melClass.Within U (fun z => z ^ m) 2 := by
  intro hw
  have h := rotatedSlit_maximal_two hm I_ne_zero ho hc hU hu hw
  apply cuts_incomparable.2
  change lowerCut ⊆ rotatedSlit I
  rw [← h]
  exact hl

theorem cut_assignments_agree {m : ℕ} (hm : m ≠ 0) :
    ∀ v, EqOn
      ((melLogPowerAssignment hm (rotatedLog_section I_ne_zero)).value v)
      ((melLogPowerAssignment hm (rotatedLog_section (neg_ne_zero.mpr I_ne_zero))).value v)
      rightSeed :=
  logPowerAssignment_agrees hm _ _ branches_agree_on_seed

theorem cut_assignments_disagree {m : ℕ} (hm : m ≠ 0) :
    ¬ EqOn
      ((melLogPowerAssignment hm (rotatedLog_section I_ne_zero)).value 1)
      ((melLogPowerAssignment hm (rotatedLog_section (neg_ne_zero.mpr I_ne_zero))).value 1)
      (upperCut ∩ lowerCut) := by
  rw [melLogPowerAssignment_value, melLogPowerAssignment_value]
  exact fun h => overlap_disagreement.2 (h overlap_disagreement.1)

#print axioms directed_union_within_two
#print axioms cuts_no_common_upper
#print axioms cut_assignments_disagree

end Incidence.MELMaximalExtensions
