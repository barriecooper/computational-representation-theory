module

public import CRT.Representations.Sections.Atlas
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

@[expose] public section

namespace Incidence.WitnessClass

open Set
open scoped ENat BigOperators

variable {A B : Type*} [PseudoMetricSpace B] (C : WitnessClass A B)

/-- The original template realizes an actual output on the specified domain.
The same tolerance bounds every point of that domain. -/
def approximate (ε : ℝ) : WitnessClass A B where
  Template := C.Template
  cost := C.cost
  realizes t D f := ∃ g, C.realizes t D g ∧ ∀ x ∈ D, dist (g x) (f x) ≤ ε
  restrict h := fun ⟨g, hg, he⟩ => ⟨g, C.restrict h hg, fun x hx => he x (h hx)⟩
  congr h := fun ⟨g, hg, he⟩ => ⟨g, hg, fun x hx => by rw [← h hx]; exact he x hx⟩

theorem exact_to_approximate {D : Set A} {f : A → B} {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ}
    (h : C.Within D f k) : (C.approximate ε).Within D f k := by
  obtain ⟨t, ht, hk⟩ := h
  exact ⟨t, ⟨f, ht, fun x _ => (dist_self (f x)).le.trans hε⟩, hk⟩

theorem approximate_mono {D : Set A} {f : A → B} {ε δ : ℝ} {k l : ℕ}
    (hεδ : ε ≤ δ) (hkl : k ≤ l) (h : (C.approximate ε).Within D f k) :
    (C.approximate δ).Within D f l := by
  obtain ⟨t, ⟨g, hg, he⟩, hk⟩ := h
  exact ⟨t, ⟨g, hg, fun x hx => (he x hx).trans hεδ⟩, hk.trans hkl⟩

theorem approximate_zero_iff {Y : Type*} [MetricSpace Y] (C : WitnessClass A Y)
    (D : Set A) (f : A → Y) (k : ℕ) :
    (C.approximate 0).Within D f k ↔ C.Within D f k := by
  constructor
  · rintro ⟨t, ⟨g, hg, he⟩, hk⟩
    exact ⟨t, C.congr (fun x hx => dist_eq_zero.mp (le_antisymm (he x hx) dist_nonneg)) hg, hk⟩
  · exact C.exact_to_approximate le_rfl

/-- Stable output transport requires a compiler for the original
realizations as well as a bound on its output map. -/
theorem approximate_transport {E : Type*} [PseudoMetricSpace E] (C' : WitnessClass A E)
    (map : B → E) (L : NNReal) (hL : LipschitzWith L map)
    (compile : C.Template → C'.Template) (budget : ℕ → ℕ)
    (charge : ∀ t, C'.cost (compile t) ≤ budget (C.cost t)) (hb : Monotone budget)
    {D : Set A} {f : A → B} {k : ℕ} {ε : ℝ}
    (realizes : ∀ t g, C.realizes t D g → C'.realizes (compile t) D (map ∘ g))
    (h : (C.approximate ε).Within D f k) :
    (C'.approximate ((L : ℝ) * ε)).Within D (map ∘ f) (budget k) := by
  obtain ⟨t, ⟨g, hg, he⟩, ht⟩ := h
  exact ⟨compile t, ⟨map ∘ g, realizes t g hg, fun x hx =>
    (hL.dist_le_mul (g x) (f x)).trans (mul_le_mul_of_nonneg_left (he x hx) L.property)⟩,
    (charge t).trans (hb ht)⟩

theorem accuracy_schedule_mono {T : Type*} (D : T → Set A) (f : T → A → B)
    (ε : ℕ → ℝ) (he : Monotone ε) :
    Monotone (fun k => {t | (C.approximate (ε k)).Within (D t) (f t) k}) :=
  fun _ _ h _ ht => C.approximate_mono (he h) h ht

variable [TopologicalSpace A]

def accuracyRegion (D : Set A) (f : A → B) (k : ℕ) (ε : ℝ) : Set A :=
  (C.approximate ε).budgetRegion D f k

theorem accuracyRegion_mono {D : Set A} {f : A → B} {k l : ℕ} {ε δ : ℝ}
    (hkl : k ≤ l) (hεδ : ε ≤ δ) :
    C.accuracyRegion D f k ε ⊆ C.accuracyRegion D f l δ := by
  rintro x ⟨U, hU⟩
  exact ⟨U, C.approximate_mono hεδ hkl hU⟩

theorem approximate_compact_threshold {D : Set A} (hD : IsCompact D)
    (f : A → B) (ε : ℝ) (k : ℕ) :
    (C.approximate ε).FiniteOpenAtlasWithin D f k ↔
      (C.approximate ε).localCost D f ≤ (k : ℕ∞) :=
  (C.approximate ε).finiteOpenAtlasWithin_compact_iff hD k

theorem approximate_relative_atlas {D K : Set A} {f : A → B} {ε : ℝ} (hK : IsCompact K)
    (k : ℕ) (h : K ⊆ C.accuracyRegion D f k ε) :
    ∃ n, ∃ a : (C.approximate ε).Atlas (Fin n) K f,
      (∀ j, ∃ U : Set A, IsOpen U ∧ U ⊆ D ∧ a.patch j = U ∩ K) ∧ a.maxChart ≤ k :=
  (C.approximate ε).relative_atlas_of_compact hK k h

theorem approximate_finite_attains {D : Set A} {f : A → B} (ε : ℝ) (k : ℕ)
    (h : (C.approximate ε).finiteOpenAtlasCost D f = (k : ℕ∞)) :
    ∃ n, ∃ a : (C.approximate ε).Atlas (Fin n) D f,
      (∀ j, IsOpen (a.patch j)) ∧ a.maxChart = k :=
  (C.approximate ε).finiteOpenAtlasCost_attains k h

/-- Selected chart outputs carry witnesses for the original class. -/
structure ApproximateReadouts {ι : Type*} {D : Set A} {f : A → B} {ε : ℝ}
    (a : (C.approximate ε).Atlas ι D f) where
  output : ι → A → B
  realizes : ∀ j, C.realizes (a.template j) (a.patch j) (output j)
  error : ∀ j x, x ∈ a.patch j → dist (output j x) (f x) ≤ ε

omit [TopologicalSpace A] in
theorem ApproximateReadouts.selected_error {ι : Type*} {D : Set A} {f : A → B} {ε : ℝ}
    {a : (C.approximate ε).Atlas ι D f} (r : C.ApproximateReadouts a)
    (select : D → ι) (hs : ∀ x : D, x.val ∈ a.patch (select x)) (x : D) :
    dist (r.output (select x) x.val) (f x.val) ≤ ε :=
  r.error _ _ (hs x)

omit [TopologicalSpace A] in
theorem ApproximateReadouts.overlap {ι : Type*} {D : Set A} {f : A → B} {ε : ℝ}
    {a : (C.approximate ε).Atlas ι D f} (r : C.ApproximateReadouts a)
    {i j : ι} {x : A} (hi : x ∈ a.patch i) (hj : x ∈ a.patch j) :
    dist (r.output i x) (r.output j x) ≤ ε + ε :=
  (dist_triangle _ (f x) _).trans (add_le_add (r.error i x hi)
    (by rw [dist_comm]; exact r.error j x hj))

/-- Exact observable image on the task subtype, with the original budget. -/
def observableImage (D : Set A) (k : ℕ) : Set (D → B) :=
  {u | ∃ g, C.Within D g k ∧ u = fun x => g x.val}

omit [TopologicalSpace A] in
/-- On a finite domain the product metric measures the uniform error.
Positive tolerances may use distinct realizations at the same budget. -/
theorem arbitrarily_accurate_iff_closure (D : Set A) [Fintype D] (f : A → B) (k : ℕ) :
    (∀ ε : ℝ, 0 < ε → (C.approximate ε).Within D f k) ↔
      (fun x : D => f x.val) ∈ closure (C.observableImage D k) := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨t, ⟨g, hg, he⟩, ht⟩ := h (ε / 2) (by positivity)
    refine ⟨fun x => g x.val, ⟨g, ⟨t, hg, ht⟩, rfl⟩, ?_⟩
    rw [dist_comm]
    exact ((dist_pi_le_iff (by positivity : 0 ≤ ε / 2)).mpr
      (fun x : D => he x.val x.property)).trans_lt (by linarith)
  · intro h ε hε
    obtain ⟨_, ⟨g, ⟨t, hg, ht⟩, rfl⟩, he⟩ := h ε hε
    rw [dist_comm] at he
    exact ⟨t, ⟨g, hg, fun x hx => (dist_pi_le_iff hε.le).mp he.le ⟨x, hx⟩⟩, ht⟩

omit [TopologicalSpace A] in
/-- Comparing exact and approximate tasks at the same nonnegative tolerance
schedule preserves tail inclusion even with permanently unattainable tasks. -/
theorem approximate_escape_subset {T F : Type*} [TopologicalSpace F]
    (D : T → Set A) (f : T → A → B) (ε : ℕ → ℝ) (hε : ∀ k, 0 ≤ ε k) (observe : T → F) :
    CRT.Escape.filtrationLocus observe (fun k => {t | (C.approximate (ε k)).Within (D t) (f t) k}) ⊆
      CRT.Escape.filtrationLocus observe (fun k => {t | C.Within (D t) (f t) k}) := by
  intro p hp
  exact mem_iInter.mpr fun k => closure_mono
    (image_mono (compl_subset_compl.mpr fun _ h => C.exact_to_approximate (hε k) h))
    (mem_iInter.mp hp k)

end Incidence.WitnessClass

namespace Incidence

open scoped BigOperators

/-- Only indices carrying an actual value enter the sum. Callers may use
the finite type of charts active at the input, with a membership proof. -/
theorem convex_blend_error {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (w : ι → ℝ) (g : ι → E) (target : E) (ε : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) (he : ∀ j, ‖g j - target‖ ≤ ε j) :
    ‖(∑ j, w j • g j) - target‖ ≤ ∑ j, w j * ε j := by
  have hsum : (∑ j, w j • (g j - target)) = (∑ j, w j • g j) - target := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, hs, one_smul]
  rw [← hsum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw j)]
  exact mul_le_mul_of_nonneg_left (he j) (hw j)

namespace WitnessClass

open Set

/-- An atlas blend at one input. The index itself certifies patch
membership, so each value used has a witnessed realization there. -/
theorem ApproximateReadouts.blend_error {A E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : WitnessClass A E} {D : Set A} {f : A → E} {ε : ℝ}
    {a : (C.approximate ε).Atlas ι D f} (r : C.ApproximateReadouts a) (x : D)
    [Fintype {j // x.val ∈ a.patch j}] (w : {j // x.val ∈ a.patch j} → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) :
    ‖(∑ j, w j • r.output j.val x.val) - f x.val‖ ≤ ε := by
  have h := convex_blend_error w (fun j => r.output j.val x.val) (f x.val)
    (fun _ => ε) hw hs (fun j => by rw [← dist_eq_norm]; exact r.error j.val x.val j.property)
  rwa [← Finset.sum_mul, hs, one_mul] at h

end WitnessClass

end Incidence
