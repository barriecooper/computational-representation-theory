module

public import CRT.Algebraic.Affine.CycleSubdivision

@[expose] public section

namespace Incidence.AffineGraph.Cycle

open Linearized

variable {R : Type} [CommRing R]

/-- Each step subdivides the closing edge left by the previous step. -/
def collapseMany (n : ℕ) (filled : Bool) :
    (m : ℕ) → OverlapComplex.Hom
      (overlap (R := R) (n + m) filled) (overlap (R := R) n filled)
  | 0 => OverlapComplex.Hom.id _
  | m+1 => (collapseMany n filled m).comp (collapse (n+m) filled)

def sectionMany (n : ℕ) (filled : Bool) :
    (m : ℕ) → OverlapComplex.Hom
      (overlap (R := R) n filled) (overlap (R := R) (n + m) filled)
  | 0 => OverlapComplex.Hom.id _
  | m+1 => (sectionMap (n+m) filled).comp (sectionMany n filled m)

theorem collapseMany_total (n m : ℕ) (filled : Bool) (e : Edges (n+m) R) :
    total n ((collapseMany (R := R) n filled m).f₁ e) = total (n+m) e := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change total n ((collapseMany (R := R) n filled m).f₁ (collapse₁ (n+m) e)) = _
    exact (ih _).trans (collapse_total _ _)

theorem sectionMany_total (n m : ℕ) (filled : Bool) (e : Edges n R) :
    total (n+m) ((sectionMany (R := R) n filled m).f₁ e) = total n e := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change total (n+m+1) (section₁ (n+m) ((sectionMany (R := R) n filled m).f₁ e)) = _
    rw [section_total, ih]

theorem many_h1 (n m : ℕ) (filled : Bool) :
    ((collapseMany (R := R) n filled m).h1).comp (sectionMany (R := R) n filled m).h1 = LinearMap.id ∧
      ((sectionMany (R := R) n filled m).h1).comp (collapseMany (R := R) n filled m).h1 = LinearMap.id := by
  induction m with
  | zero => simp [collapseMany, sectionMany, OverlapComplex.Hom.h1_id]
  | succ m ih =>
    obtain ⟨hc, hs⟩ := subdivision_h1 (R := R) (n+m) filled
    simp only [collapseMany, sectionMany, OverlapComplex.Hom.h1_comp]
    constructor
    · apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      have he := LinearMap.congr_fun hc ((sectionMany (R := R) n filled m).h1 x)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at he
      rw [he]
      exact LinearMap.congr_fun ih.1 x
    · apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      have he := LinearMap.congr_fun ih.2 ((collapse (R := R) (n+m) filled).h1 x)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at he
      rw [he]
      exact LinearMap.congr_fun hs x

/-- The old homotopy transported through the last subdivision, plus
the homotopy supported at the last inserted vertex. -/
def manyHomotopy (n : ℕ) (filled : Bool) :
    (m : ℕ) → Edges (n+m) R →ₗ[R] Vertices (n+m) R
  | 0 => 0
  | m+1 => homotopy (n+m) + (section₀ (n+m)).comp
      ((manyHomotopy n filled m).comp (collapse₁ (n+m)))

theorem many_homotopy₁ (n m : ℕ) (filled : Bool) (e : Edges (n+m) R) :
    e - (sectionMany (R := R) n filled m).f₁ ((collapseMany (R := R) n filled m).f₁ e) =
      (graph (n+m)).deltaOver (manyHomotopy n filled m e) := by
  induction m with
  | zero => simp [manyHomotopy, collapseMany, sectionMany, OverlapComplex.Hom.id]
  | succ m ih =>
    let k := n+m
    let d := collapse₁ k e
    let a := (sectionMany (R := R) n filled m).f₁ ((collapseMany (R := R) n filled m).f₁ d)
    change e - section₁ k a = (graph (k+1)).deltaOver
      (homotopy k e + section₀ k (manyHomotopy n filled m d))
    have h₁ : d - a = (graph k).deltaOver (manyHomotopy n filled m d) := ih d
    have hs := LinearMap.congr_fun (section_square₀ (R := R) k) (manyHomotopy n filled m d)
    change (graph (k+1)).deltaOver (section₀ k (manyHomotopy n filled m d)) =
      section₁ k ((graph k).deltaOver (manyHomotopy n filled m d)) at hs
    rw [map_add, ← homotopy_degree₁, hs, ← h₁, map_sub]
    change e - section₁ k a = e - section₁ k d + (section₁ k d - section₁ k a)
    abel

theorem many_homotopy₀ (n m : ℕ) (filled : Bool) (u : Vertices (n+m) R) :
    u - (sectionMany (R := R) n filled m).f₀ ((collapseMany (R := R) n filled m).f₀ u) =
      manyHomotopy n filled m ((graph (n+m)).deltaOver u) := by
  induction m with
  | zero => simp [manyHomotopy, collapseMany, sectionMany, OverlapComplex.Hom.id]
  | succ m ih =>
    let k := n+m
    let d := collapse₀ k u
    let a := (sectionMany (R := R) n filled m).f₀ ((collapseMany (R := R) n filled m).f₀ d)
    change u - section₀ k a = homotopy k ((graph (k+1)).deltaOver u) +
      section₀ k (manyHomotopy n filled m (collapse₁ k ((graph (k+1)).deltaOver u)))
    have h₀ : d - a = manyHomotopy n filled m ((graph k).deltaOver d) := ih d
    have hc := LinearMap.congr_fun (collapse_square₀ (R := R) k) u
    change (graph k).deltaOver d = collapse₁ k ((graph (k+1)).deltaOver u) at hc
    rw [← homotopy_degree₀, ← hc, ← h₀, map_sub]
    change u - section₀ k a = u - section₀ k d + (section₀ k d - section₀ k a)
    abel

/-- The old path keeps its original bound. Only the closing coordinate
accumulates one new contribution per subdivision. -/
theorem collapseMany_bounds (n m : ℕ) (filled : Bool) (e : Edges (n+m) ℝ)
    (ε δ : ℝ) (hp : ∀ i, ‖e (.inl i)‖ ≤ ε) (hc : ‖e (.inr ())‖ ≤ δ) :
    (∀ i, ‖(collapseMany (R := ℝ) n filled m).f₁ e (.inl i)‖ ≤ ε) ∧
      ‖(collapseMany (R := ℝ) n filled m).f₁ e (.inr ())‖ ≤ (m : ℝ) * ε + δ := by
  induction m generalizing δ with
  | zero => exact ⟨hp, by simpa [collapseMany, OverlapComplex.Hom.id] using hc⟩
  | succ m ih =>
    have hh : ‖collapse₁ (n+m) e (.inr ())‖ ≤ ε + δ :=
      (norm_add_le _ _).trans (add_le_add (hp (Fin.last _)) hc)
    obtain ⟨h₀, h₁⟩ := ih (collapse₁ (n+m) e) (ε+δ) (fun i => hp i.castSucc) hh
    refine ⟨h₀, h₁.trans_eq ?_⟩
    push_cast
    ring

theorem collapseMany_sup (n m : ℕ) (filled : Bool) (e : Edges (n+m) ℝ)
    {ε : ℝ} (h : Uniform e ε) :
    Uniform ((collapseMany (R := ℝ) n filled m).f₁ e) ((m+1 : ℝ) * ε) := by
  obtain ⟨hp, hc⟩ := collapseMany_bounds n m filled e ε ε (fun i => h (.inl i)) (h (.inr ()))
  have he : 0 ≤ ε := (norm_nonneg _).trans (h (.inr ()))
  intro i
  rcases i with i | ⟨⟩
  · exact (hp i).trans (by nlinarith)
  · exact hc.trans_eq (by ring)

theorem collapseMany_unit (n m : ℕ) (filled : Bool) :
    (∀ i, (collapseMany (R := ℝ) n filled m).f₁ (fun _ => (1 : ℝ)) (.inl i) = 1) ∧
      (collapseMany (R := ℝ) n filled m).f₁ (fun _ => (1 : ℝ)) (.inr ()) = (m+1 : ℝ) := by
  induction m with
  | zero => exact ⟨fun _ => rfl, by norm_num [collapseMany, OverlapComplex.Hom.id]⟩
  | succ m ih =>
    have hp (e : Edges (n+m) ℝ) (i : Fin n) (h : ∀ j, e (.inl j) = 1) :
        (collapseMany (R := ℝ) n filled m).f₁ e (.inl i) = 1 := by
      clear ih
      induction m with
      | zero => exact h i
      | succ m ih => exact ih (collapse₁ (n+m) e) (fun j => h j.castSucc)
    have h₀ : ∀ i, (collapseMany (R := ℝ) n filled (m+1)).f₁ (fun _ => (1 : ℝ)) (.inl i) = 1 :=
      fun i => hp (collapse₁ (n+m) (fun _ => 1)) i (fun _ => rfl)
    refine ⟨h₀, ?_⟩
    have ht := collapseMany_total n (m+1) filled (fun _ => (1 : ℝ))
    change (∑ i : Fin n, (collapseMany (R := ℝ) n filled (m+1)).f₁ (fun _ => (1 : ℝ)) (.inl i)) +
      (collapseMany (R := ℝ) n filled (m+1)).f₁ (fun _ => (1 : ℝ)) (.inr ()) = _ at ht
    simp only [h₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      total_constant, Nat.cast_add, Nat.cast_one] at ht
    push_cast at ht ⊢
    linarith

theorem collapseMany_no_uniform_constant (L : ℝ) :
    ∃ m, ¬ ∀ e : Edges (0+m) ℝ, Uniform e 1 →
      Uniform ((collapseMany (R := ℝ) 0 false m).f₁ e) L := by
  obtain ⟨m, hm⟩ := exists_nat_gt L
  refine ⟨m, fun h => ?_⟩
  have he := h (fun _ => 1) (fun _ => by simp) (.inr ())
  rw [(collapseMany_unit 0 m false).2, Real.norm_of_nonneg (by positivity)] at he
  linarith

end Incidence.AffineGraph.Cycle
