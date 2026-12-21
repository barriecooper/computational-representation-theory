module

public import CRT.Algebraic.Feedback.Quadratic
public import CRT.Analytic.Sections
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.LinearCombination

/-!
# Quadratic feedback in root coordinates

Convert between equilibria and square roots of the discriminant to
describe branch choices and their analytic continuation.
-/

@[expose] public section

namespace Incidence.QuadraticFeedback

open Complex Set

/-- Input admitting this equilibrium for the given coefficient. -/
def inputOf (a z : ℂ) : ℂ := z - a * z ^ 2

/-- Square of the root coordinate at an equilibrium. -/
def discriminant (a x : ℂ) : ℂ := 1 - 4 * a * x

/-- Signed root coordinate of an equilibrium. -/
def rootOf (a z : ℂ) : ℂ := 1 - 2 * a * z

/-- Recover a branch value from a signed root for nonzero coefficient. -/
noncomputable def branchOf (a q : ℂ) : ℂ := (1 - q) / (2 * a)

/-- Invert the affine discriminant for nonzero coefficient. -/
noncomputable def inputFromDiscriminant (a q : ℂ) : ℂ := (1 - q) / (4 * a)

/-- The square forgets the sign and depends only on the input. -/
theorem rootOf_sq (a z : ℂ) : rootOf a z ^ 2 = discriminant a (inputOf a z) := by
  unfold rootOf discriminant inputOf
  ring

/-- Recover the chosen root on a parametrised branch. -/
theorem rootOf_branchOf {a : ℂ} (ha : a ≠ 0) (q : ℂ) :
    rootOf a (branchOf a q) = q := by
  unfold rootOf branchOf
  field_simp
  ring

/-- Recover the original equilibrium in branch coordinates. -/
theorem branchOf_rootOf {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    branchOf a (rootOf a z) = z := by
  unfold rootOf branchOf
  field_simp
  ring

/-- The input parametrisation has the specified discriminant. -/
theorem discriminant_inputFrom {a : ℂ} (ha : a ≠ 0) (q : ℂ) :
    discriminant a (inputFromDiscriminant a q) = q := by
  unfold discriminant inputFromDiscriminant
  field_simp
  ring

/-- The square constraint characterises equilibria. -/
theorem root_equation_iff {a x z : ℂ} (ha : a ≠ 0) :
    rootOf a z ^ 2 = discriminant a x ↔ inputOf a z = x := by
  rw [rootOf_sq]
  constructor
  · intro h
    have he : (4 * a) * (inputOf a z - x) = 0 := by
      unfold discriminant at h
      linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) ha))
  · intro h
    rw [h]

/-- Over the double-cover coordinate the state is a global affine
function. The two opposite coordinates give the same input. -/
theorem double_cover_branch {a : ℂ} (ha : a ≠ 0) (t : ℂ) :
    inputOf a (branchOf a t) = inputFromDiscriminant a (t ^ 2) := by
  apply (root_equation_iff ha).mp
  rw [rootOf_branchOf ha, discriminant_inputFrom ha]

/-- Opposite nonzero roots yield distinct states over one input. -/
theorem double_cover_opposite_states {a t : ℂ} (ha : a ≠ 0) (ht : t ≠ 0) :
    inputOf a (branchOf a t) = inputOf a (branchOf a (-t)) ∧
      branchOf a t ≠ branchOf a (-t) := by
  constructor
  · rw [double_cover_branch ha, double_cover_branch ha, neg_sq]
  · intro h
    have he := congrArg (rootOf a) h
    rw [rootOf_branchOf ha, rootOf_branchOf ha] at he
    apply ht
    linear_combination he / 2

/-- Branch sections on any specified domain. The pointwise inverse maps
preserve the base parameter and recover the entire state section. -/
theorem branch_section_iff {a : ℂ} (ha : a ≠ 0) (U : Set ℂ) (q : ℂ → ℂ) :
    IsHolomorphicSection (inputOf a) U (branchOf a ∘ q) ↔
      DifferentiableOn ℂ q U ∧ EqOn (fun x => q x ^ 2) (discriminant a) U := by
  constructor
  · rintro ⟨hd, hs⟩
    refine ⟨?_, fun x hx => ?_⟩
    · have hr : Differentiable ℂ (rootOf a) := by
        unfold rootOf
        fun_prop
      have he : rootOf a ∘ (branchOf a ∘ q) = q := funext fun x => rootOf_branchOf ha (q x)
      rw [← he]
      exact hr.comp_differentiableOn hd
    · change q x ^ 2 = _
      rw [← rootOf_branchOf ha (q x)]
      exact (root_equation_iff ha).mpr (hs hx)
  · rintro ⟨hd, hs⟩
    have hb : Differentiable ℂ (branchOf a) := by
      unfold branchOf
      fun_prop
    refine ⟨hb.comp_differentiableOn hd, fun x hx => (root_equation_iff ha).mp ?_⟩
    change rootOf a (branchOf a (q x)) ^ 2 = _
    rw [rootOf_branchOf ha]
    exact hs hx

noncomputable def slitRoot (q : ℂ) : ℂ := Complex.exp (Complex.log q / 2)

theorem slitRoot_sq {q : ℂ} (hq : q ∈ Complex.slitPlane) : slitRoot q ^ 2 = q := by
  rw [slitRoot, pow_two, ← Complex.exp_add, show Complex.log q / 2 + Complex.log q / 2 =
    Complex.log q by ring, Complex.exp_log (Complex.slitPlane_ne_zero hq)]

theorem slitRoot_analyticAt {q : ℂ} (hq : q ∈ Complex.slitPlane) :
    AnalyticAt ℂ slitRoot q := by
  exact (analyticAt_clog hq |>.div_const (c := 2)).cexp

theorem slit_branch {a : ℂ} (ha : a ≠ 0) :
    IsHolomorphicSection (inputOf a) (discriminant a ⁻¹' Complex.slitPlane)
      (branchOf a ∘ slitRoot ∘ discriminant a) := by
  apply (branch_section_iff ha _ _).mpr
  have hd : Differentiable ℂ (discriminant a) := by
    unfold discriminant
    fun_prop
  exact ⟨fun x hx => ((slitRoot_analyticAt hx).differentiableAt.comp x (hd x)).differentiableWithinAt,
    fun x hx => slitRoot_sq hx⟩

theorem no_continuous_square_root :
    ¬ ∃ q : ℂ → ℂ, ContinuousOn q ({0}ᶜ : Set ℂ) ∧
      EqOn (fun x => q x ^ 2) id ({0}ᶜ : Set ℂ) := by
  rintro ⟨q, hc, he⟩
  let half : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * I)
  have hhalf : Continuous half := by unfold half; fun_prop
  let loop : ℝ → ℂ := fun t => half t ^ 2
  have hloop : Continuous loop := hhalf.pow 2
  have hne (t : ℝ) : half t ≠ 0 := Complex.exp_ne_zero _
  have hm (t : ℝ) : loop t ∈ ({0}ᶜ : Set ℂ) := pow_ne_zero _ (hne t)
  let ratio : ℝ → ℂ := fun t => q (loop t) / half t
  have hratio : Continuous ratio :=
    (hc.comp_continuous hloop hm).div hhalf hne
  have signs : MapsTo ratio univ ({1, -1} : Set ℂ) := by
    intro t _
    have h : ratio t ^ 2 = 1 := by
      change (q (loop t) / half t) ^ 2 = 1
      have hq : q (loop t) ^ 2 = loop t := he (hm t)
      rw [div_pow, hq, show loop t = half t ^ 2 from rfl, div_self (pow_ne_zero _ (hne t))]
    simpa only [mem_insert_iff, mem_singleton_iff] using sq_eq_one_iff.mp h
  have equal : ratio 0 = ratio Real.pi :=
    isPreconnected_univ.constant_of_mapsTo
      (Set.Finite.isDiscrete (finite_singleton (-1 : ℂ) |>.insert 1))
      hratio.continuousOn signs (mem_univ _) (mem_univ _)
  have h0 : half 0 = 1 := by simp [half]
  have hp : half Real.pi = -1 := exp_pi_mul_I
  have hl0 : loop 0 = 1 := by simp [loop, h0]
  have hlp : loop Real.pi = 1 := by simp [loop, hp]
  have hq : q 1 = -(q 1) := by simpa [ratio, hl0, hlp, h0, hp, div_neg] using equal
  have hz : q 1 = 0 := by linear_combination hq / 2
  have h1 := he (x := 1) (by simp)
  simp [hz] at h1

theorem no_continuous_equilibrium_branch {a : ℂ} (ha : a ≠ 0) :
    ¬ ∃ z : ℂ → ℂ, ContinuousOn z (discriminant a ⁻¹' ({0}ᶜ : Set ℂ)) ∧
      EqOn (inputOf a ∘ z) id (discriminant a ⁻¹' ({0}ᶜ : Set ℂ)) := by
  rintro ⟨z, hc, hz⟩
  apply no_continuous_square_root
  have hw : Continuous (inputFromDiscriminant a) := by unfold inputFromDiscriminant; fun_prop
  have hr : Continuous (rootOf a) := by unfold rootOf; fun_prop
  have hm : MapsTo (inputFromDiscriminant a) ({0}ᶜ : Set ℂ)
      (discriminant a ⁻¹' ({0}ᶜ : Set ℂ)) := by
    intro x hx
    simpa only [mem_preimage, discriminant_inputFrom ha] using hx
  refine ⟨rootOf a ∘ z ∘ inputFromDiscriminant a,
    hr.comp_continuousOn (hc.comp hw.continuousOn hm), fun q hq => ?_⟩
  have hs := (root_equation_iff ha).mpr (hz (hm hq))
  exact hs.trans (discriminant_inputFrom ha q)

noncomputable def oppositeSlitRoot (q : ℂ) : ℂ := I * slitRoot (-q)

theorem oppositeSlitRoot_sq {q : ℂ} (hq : -q ∈ slitPlane) : oppositeSlitRoot q ^ 2 = q := by
  rw [oppositeSlitRoot, mul_pow, slitRoot_sq hq, pow_two, I_mul_I, neg_one_mul, neg_neg]

theorem oppositeSlitRoot_analyticAt {q : ℂ} (hq : -q ∈ slitPlane) :
    AnalyticAt ℂ oppositeSlitRoot q :=
  analyticAt_const.mul ((slitRoot_analyticAt hq).comp analyticAt_id.neg)

theorem slits_cover_punctured :
    slitPlane ∪ (Neg.neg ⁻¹' slitPlane) = ({0}ᶜ : Set ℂ) := by
  ext q
  change (q ∈ slitPlane ∨ -q ∈ slitPlane) ↔ q ≠ 0
  constructor
  · rintro (h | h)
    · exact slitPlane_ne_zero h
    · simpa using slitPlane_ne_zero h
  · intro h
    by_cases hi : q.im = 0
    · have hr : q.re ≠ 0 := fun hr => h (Complex.ext (by simpa using hr) (by simpa using hi))
      rcases lt_or_gt_of_ne hr with hneg | hpos
      · exact Or.inr (mem_slitPlane_iff.mpr (Or.inl (by simpa using neg_pos.mpr hneg)))
      · exact Or.inl (mem_slitPlane_iff.mpr (Or.inl hpos))
    · exact Or.inl (mem_slitPlane_iff.mpr (Or.inr hi))

/-- The two slit charts meet at both I and -I. The explicit square roots
agree at the upper point and have opposite sign at the lower point. -/
theorem slit_transition_points :
    slitRoot I = oppositeSlitRoot I ∧ slitRoot (-I) = -oppositeSlitRoot (-I) := by
  have hI : I = exp ((Real.pi : ℂ) / 2 * I) := exp_pi_div_two_mul_I.symm
  have hneg : (-1 : ℂ) = exp ((Real.pi : ℂ) * I) := exp_pi_mul_I.symm
  constructor
  · rw [oppositeSlitRoot, slitRoot, slitRoot, log_I, log_neg_I]
    calc
      _ = exp ((Real.pi : ℂ) / 2 * I) * exp (-((Real.pi : ℂ) / 2 * I) / 2) := by
        rw [← exp_add]
        congr 1
        ring
      _ = _ := by rw [← hI]; congr 2; ring
  · rw [oppositeSlitRoot, neg_neg, slitRoot, slitRoot, log_neg_I, log_I]
    calc
      _ = exp ((Real.pi : ℂ) * I) *
          (exp ((Real.pi : ℂ) / 2 * I) * exp ((Real.pi : ℂ) / 2 * I / 2)) := by
        rw [← exp_add, ← exp_add, ← exp_periodic _]
        congr 1
        ring
      _ = _ := by rw [← hI, ← hneg, neg_one_mul]

theorem opposite_slit_branch {a : ℂ} (ha : a ≠ 0) :
    IsHolomorphicSection (inputOf a) ((fun x => -discriminant a x) ⁻¹' slitPlane)
      (branchOf a ∘ oppositeSlitRoot ∘ discriminant a) := by
  apply (branch_section_iff ha _ _).mpr
  have hd : Differentiable ℂ (discriminant a) := by unfold discriminant; fun_prop
  exact ⟨fun x hx =>
    ((oppositeSlitRoot_analyticAt hx).differentiableAt.comp x (hd x)).differentiableWithinAt,
    fun x hx => oppositeSlitRoot_sq hx⟩

theorem slit_branches_disagree {a : ℂ} (ha : a ≠ 0) :
    ¬ EqOn (branchOf a ∘ slitRoot ∘ discriminant a)
      (branchOf a ∘ oppositeSlitRoot ∘ discriminant a)
      (discriminant a ⁻¹' slitPlane ∩ (fun x => -discriminant a x) ⁻¹' slitPlane) := by
  intro same
  let x := inputFromDiscriminant a (-I)
  have hd : discriminant a x = -I := discriminant_inputFrom ha (-I)
  have hi : I ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simp))
  have hni : -I ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simp))
  have hx : x ∈ discriminant a ⁻¹' slitPlane ∩ (fun x => -discriminant a x) ⁻¹' slitPlane := by
    change discriminant a x ∈ slitPlane ∧ -discriminant a x ∈ slitPlane
    rw [hd, neg_neg]
    exact ⟨hni, hi⟩
  have hs := congrArg (rootOf a) (same hx)
  change rootOf a (branchOf a (slitRoot (discriminant a x))) =
    rootOf a (branchOf a (oppositeSlitRoot (discriminant a x))) at hs
  rw [rootOf_branchOf ha, rootOf_branchOf ha, hd, slit_transition_points.2] at hs
  have hz : oppositeSlitRoot (-I) = 0 := by linear_combination -hs / 2
  have hh := oppositeSlitRoot_sq (q := -I) (by simpa using hi)
  apply I_ne_zero
  rw [hz] at hh
  simpa using (neg_eq_zero.mp (by simpa using hh.symm : -I = 0))

/-- On a connected overlap avoiding the branch point, two actual roots
differ by one fixed sign. Agreement at a single point forces agreement on
that overlap. -/
theorem roots_eqOn_of_eq_at {U : Set ℂ} (connected : IsPreconnected U)
    {q f g : ℂ → ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (froot : EqOn (fun x => f x ^ 2) q U) (groot : EqOn (fun x => g x ^ 2) q U)
    (hne : ∀ x ∈ U, q x ≠ 0) {x₀ : ℂ} (hx₀ : x₀ ∈ U) (same : f x₀ = g x₀) :
    EqOn f g U := by
  have gn (x : ℂ) (hx : x ∈ U) : g x ≠ 0 := by
    intro hz
    apply hne x hx
    have hh : g x ^ 2 = q x := groot hx
    simpa [hz] using hh.symm
  have hs : MapsTo (fun x => f x / g x) U ({1, -1} : Set ℂ) := by
    intro x hx
    have hh : (f x / g x) ^ 2 = 1 := by
      have h₁ : f x ^ 2 = q x := froot hx
      have h₂ : g x ^ 2 = q x := groot hx
      rw [div_pow, h₁, h₂, div_self (hne x hx)]
    simpa only [mem_insert_iff, mem_singleton_iff] using sq_eq_one_iff.mp hh
  intro x hx
  have ratio := connected.constant_of_mapsTo
    (Set.Finite.isDiscrete (finite_singleton (-1 : ℂ) |>.insert 1)) (hf.div hg gn) hs hx hx₀
  change f x / g x = f x₀ / g x₀ at ratio
  rw [same, div_self (gn x₀ hx₀)] at ratio
  exact (div_eq_iff (gn x hx)).mp ratio |>.trans (one_mul _)

/-- Glue specified state sections with a fixed readout iff they actually
agree on the overlaps. The given readout survives the gluing. -/
theorem glue_branches_with_readout_iff {ι : Type*} (a : ℂ) (D : ι → Set ℂ)
    (localBranch : ι → ℂ → ℂ) (read observable : ℂ → ℂ)
    (ho : ∀ i, IsOpen (D i))
    (hs : ∀ i, IsHolomorphicSection (inputOf a) (D i) (localBranch i))
    (hr : ∀ i, EqOn (read ∘ localBranch i) observable (D i)) :
    (∃ z, IsHolomorphicSection (inputOf a) (⋃ i, D i) z ∧
      EqOn (read ∘ z) observable (⋃ i, D i) ∧ ∀ i, EqOn z (localBranch i) (D i)) ↔
      ∀ i j, EqOn (localBranch i) (localBranch j) (D i ∩ D j) := by
  constructor
  · rintro ⟨z, _, _, hz⟩ i j x hx
    exact (hz i hx.1).symm.trans (hz j hx.2)
  · intro compatible
    obtain ⟨z, hz, agrees, _⟩ := glue_holomorphic_sections D localBranch ho hs compatible
    refine ⟨z, hz, ?_, agrees⟩
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (congrArg read (agrees i hi)).trans (hr i hi)

/-- The squared displacement is determined by the input even though a
continuous global choice of the state on the punctured plane is impossible. -/
theorem squared_displacement_readout {a x z : ℂ} (ha : a ≠ 0)
    (hs : inputOf a z = x) :
    (z - 1 / (2 * a)) ^ 2 = (1 / (4 * a) - x) / a := by
  rw [← hs]
  unfold inputOf
  field_simp
  ring

end Incidence.QuadraticFeedback
