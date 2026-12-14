module

public import CRT.Representations.Sections.Core
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.LinearAlgebra.Isomorphisms

/-! Two limits of observable comparison. Graph states see only reachable
vectors. A ratio witness has a separate continuity condition at zero. -/

@[expose] public section
namespace Incidence.BoundarySpan
open Filter Topology
noncomputable section

section Frames
variable {𝕜 P V W I : Type} [Field 𝕜]
  [AddCommGroup P] [Module 𝕜 P] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] [AddCommGroup I] [Module 𝕜 I]

/-- Keep the input alongside the reachable intermediate state. -/
def framed (f : P →ₗ[𝕜] V) (h : V →ₗ[𝕜] I) : BoundarySpan P I where
  State := {p : P × V // f p.1 = p.2}
  input p := p.val.1
  output p := h p.val.2

def framedMap {f : P →ₗ[𝕜] V} {h : V →ₗ[𝕜] I} {f' : P →ₗ[𝕜] W} {h' : W →ₗ[𝕜] I}
    (g : V →ₗ[𝕜] W) (hf : g.comp f = f') (hh : h'.comp g = h) :
    (framed f h).Map (framed f' h') where
  act p := ⟨(p.val.1,g p.val.2),by
    change f' p.val.1 = g p.val.2
    rw [← hf,LinearMap.comp_apply,p.property]⟩
  input_eq := rfl
  output_eq := funext fun p => LinearMap.congr_fun hh p.val.2

/-- Invisible reachable vectors are the kernel of the restricted readout. -/
def reachableQuotient (f : P →ₗ[𝕜] V) (h : V →ₗ[𝕜] I) :
    (f.range ⧸ (h.domRestrict f.range).ker) ≃ₗ[𝕜] (h.comp f).range := by
  have he : (h.domRestrict f.range).range = (h.comp f).range := by
    change (h.comp f.range.subtype).range = _
    rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.range_comp]
  exact (h.domRestrict f.range).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ he)

end Frames

/-- A real scalar multiplier must reproduce a specified activation. -/
def ratio (σ : ℝ → ℝ) : BoundarySpan ℝ ℝ where
  State := {p : ℝ × ℝ // p.1 * p.2 = σ p.1}
  input p := p.val.1
  output p := p.val.1 * p.val.2

def multiplier {σ : ℝ → ℝ} (s : (ratio σ).Section (id : ℝ → ℝ)) (x : ℝ) : ℝ :=
  (s.val x).val.2

theorem multiplier_eq {σ : ℝ → ℝ} (s : (ratio σ).Section (id : ℝ → ℝ)) (x : ℝ) :
    x * multiplier s x = σ x := by
  have he : (s.val x).val.1 = x := congrFun s.property x
  have h := (s.val x).property
  change (s.val x).val.1 * multiplier s x = σ (s.val x).val.1 at h
  rwa [he] at h

/-- Continuity is required of the multiplier at zero, in addition to
the ordinary section equation. Its value there must be the derivative. -/
theorem ratio_extension (σ : ℝ → ℝ) (a : ℝ) :
    (∃ s : (ratio σ).Section (id : ℝ → ℝ), ContinuousAt (multiplier s) 0 ∧
      multiplier s 0 = a) ↔ σ 0 = 0 ∧ HasDerivAt σ a 0 := by
  constructor
  · rintro ⟨s,hc,rfl⟩
    have h0 : σ 0 = 0 := by simpa using (multiplier_eq s 0).symm
    refine ⟨h0,hasDerivAt_iff_tendsto_slope.mpr ?_⟩
    apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hn : x ≠ 0 := hx
    rw [slope_def_field,h0,sub_zero,sub_zero,eq_div_iff hn,mul_comm,multiplier_eq]
  · rintro ⟨h0,hd⟩
    let f := Function.update (fun x => (σ x - σ 0) / (x - 0)) 0 a
    have hf (x) : x * f x = σ x := by
      by_cases hx : x = 0
      · simp [hx,h0]
      · simp [f,Function.update_of_ne hx,h0,mul_div_cancel₀ _ hx]
    exact ⟨⟨fun x => ⟨(x,f x),hf x⟩,rfl⟩,hd.continuousAt_div,by change f 0 = a; simp [f]⟩

def relu (x : ℝ) := max 0 x

theorem relu_observable : Continuous relu ∧ (ratio relu).Represents id relu := by
  refine ⟨continuous_const.max continuous_id,?_⟩
  let f : ℝ → ℝ := fun x => if x ≤ 0 then 0 else 1
  have hf (x) : x * f x = relu x := by
    by_cases h : x ≤ 0
    · simp [f,h,relu]
    · simp [f,h,relu,max_eq_right (le_of_not_ge h)]
  exact ⟨⟨fun x => ⟨(x,f x),hf x⟩,rfl⟩,funext hf⟩

/-- Even local continuity at the common endpoint fails for every branch choice. -/
theorem relu_no_extension (s : (ratio relu).Section (id : ℝ → ℝ)) :
    ¬ ContinuousAt (multiplier s) 0 := by
  intro hc
  have hl : Tendsto (multiplier s) (𝓝[<] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hn : x < 0 := hx
    apply mul_left_cancel₀ hn.ne
    rw [multiplier_eq,mul_zero,relu,max_eq_left hn.le]
  have hr : Tendsto (multiplier s) (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hn : 0 < x := hx
    apply mul_left_cancel₀ hn.ne'
    rw [multiplier_eq,mul_one,relu,max_eq_right hn.le]
  exact zero_ne_one ((tendsto_nhds_unique hl (hc.tendsto.mono_left nhdsWithin_le_nhds)).trans
    (tendsto_nhds_unique hr (hc.tendsto.mono_left nhdsWithin_le_nhds)).symm)

end
end Incidence.BoundarySpan
