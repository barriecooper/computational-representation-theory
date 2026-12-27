module

public import CRT.Algebraic.Affine.WeightedRepair
public import CRT.Algebraic.Affine.RepeatedSubdivision

/-!
# Sharing the defect of a single edge
The balanced subdivision preserves totals and divides the uniform bound.
-/

@[expose] public section

namespace Incidence.AffineGraph.Cycle

open Linearized
open scoped BigOperators

/-- A section of repeated subdivision from the single loop. Every
fine edge receives an equal share of the coarse integrated value. -/
noncomputable def balanced₁ (m : ℕ) : Edges 0 ℝ →ₗ[ℝ] Edges (0+m) ℝ where
  toFun e _ := e (.inr ()) / (m+1)
  map_add' e f := by funext i; exact add_div ..
  map_smul' a e := by funext i; exact mul_div_assoc ..

def balanced₀ (m : ℕ) : Vertices 0 ℝ →ₗ[ℝ] Vertices (0+m) ℝ where
  toFun u _ := u 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem total_zero (e : Edges 0 ℝ) : total 0 e = e (.inr ()) := by simp [total]

theorem balanced_total (m : ℕ) (e : Edges 0 ℝ) :
    total (0+m) (balanced₁ m e) = total 0 e := by
  change total (0+m) (fun _ => e (.inr ()) / (m+1)) = _
  rw [total_constant, nsmul_eq_mul, Nat.zero_add, Nat.cast_add, Nat.cast_one, total_zero]
  field_simp

noncomputable def balanced (m : ℕ) (filled : Bool) :
    OverlapComplex.Hom (overlap (R := ℝ) 0 filled) (overlap (R := ℝ) (0+m) filled) where
  f₀ := balanced₀ m
  f₁ := balanced₁ m
  f₂ := LinearMap.id
  map₀ := by
    apply LinearMap.ext
    intro x
    funext e
    change x 0 - x 0 = (x 0 - x (Fin.last 0)) / (m+1)
    rw [show Fin.last 0 = (0 : Fin 1) from rfl, sub_self, zero_div]
  map₁ := by
    apply LinearMap.ext
    intro e
    cases filled
    · rfl
    · exact balanced_total m e

theorem balanced_retraction (m : ℕ) (filled : Bool) (e : Edges 0 ℝ) :
    (collapseMany (R := ℝ) 0 filled m).f₁ (balanced₁ m e) = e := by
  have h := (collapseMany_total 0 m filled (balanced₁ m e)).trans (balanced_total m e)
  rw [total_zero, total_zero] at h
  funext i
  rcases i with i | ⟨⟩
  · exact i.elim0
  · exact h

theorem balanced_unweighted (m : ℕ) (e : Edges 0 ℝ) {ε : ℝ} (h : Uniform e ε) :
    Uniform (balanced₁ m e) (ε / (m+1)) := by
  intro i
  have hm : 0 < (m+1 : ℝ) := by positivity
  change ‖e (.inr ()) / (m+1 : ℝ)‖ ≤ _
  rw [norm_div, Real.norm_of_nonneg hm.le]
  exact div_le_div_of_nonneg_right (h _) hm.le

/-- For a normalized loop, all refined edges have length 1/(m+1).
Collapse and balanced lift then have constant one, uniformly in m. -/
theorem normalized_transport (m : ℕ) (filled : Bool) {ε : ℝ} :
    (∀ e : Edges (0+m) ℝ, Weighted (fun _ => 1 / (m+1)) e ε →
      Uniform ((collapseMany (R := ℝ) 0 filled m).f₁ e) ε) ∧
    (∀ e : Edges 0 ℝ, Uniform e ε →
      Weighted (fun _ => 1 / (m+1)) (balanced₁ m e) ε) := by
  constructor
  · intro e he i
    have ht := total_weighted_bound _ _ he
    have hl : total (0+m) (fun _ => (1 : ℝ) / (m+1)) = 1 := by
      rw [total_constant, nsmul_eq_mul, Nat.zero_add, Nat.cast_add, Nat.cast_one]
      field_simp
    rw [hl, one_mul] at ht
    rcases i with i | ⟨⟩
    · exact i.elim0
    · rw [← total_zero ((collapseMany (R := ℝ) 0 filled m).f₁ e), collapseMany_total]
      exact ht
  · intro e he i
    exact (balanced_unweighted m e he i).trans_eq (by ring)

def integrate (m : ℕ) : Edges m ℝ →ₗ[ℝ] Vertices m ℝ where
  toFun := potential m
  map_add' e f := by
    funext i
    change (∑ k ∈ Finset.range i.val, edgeValue m (e+f) k) =
      (∑ k ∈ Finset.range i.val, edgeValue m e k) + ∑ k ∈ Finset.range i.val, edgeValue m f k
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k < m <;> simp [edgeValue,h]
  map_smul' a e := by
    funext i
    change (∑ k ∈ Finset.range i.val, edgeValue m (a • e) k) =
      a • (∑ k ∈ Finset.range i.val, edgeValue m e k)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k < m <;> simp [edgeValue,h]

noncomputable def balancedHomotopy (m : ℕ) (filled : Bool) :
    Edges (0+m) ℝ →ₗ[ℝ] Vertices (0+m) ℝ :=
  (integrate (0+m)).comp
    (LinearMap.id - (balanced₁ m).comp (collapseMany (R := ℝ) 0 filled m).f₁)

theorem balanced_homotopy₁ (m : ℕ) (filled : Bool) (e : Edges (0+m) ℝ) :
    e - balanced₁ m ((collapseMany (R := ℝ) 0 filled m).f₁ e) =
      (graph (0+m)).deltaOver (balancedHomotopy m filled e) := by
  have ht : total (0+m) (e - balanced₁ m ((collapseMany (R := ℝ) 0 filled m).f₁ e)) = 0 := by
    rw [map_sub, balanced_total, collapseMany_total, sub_self]
  exact (potential_exact _ _ ht).symm

theorem anchored_determined (m : ℕ) (u v : Vertices m ℝ) (h₀ : u 0 = v 0)
    (hδ : (graph m).deltaOver u = (graph m).deltaOver v) : u = v := by
  funext j
  refine Fin.induction h₀ (fun i ih => ?_) j
  have h : u i.succ - u i.castSucc = v i.succ - v i.castSucc :=
    congrFun hδ (.inl i)
  linarith

theorem balanced_homotopy₀ (m : ℕ) (filled : Bool) (u : Vertices (0+m) ℝ) :
    u - (fun _ => u 0) = balancedHomotopy m filled ((graph (0+m)).deltaOver u) := by
  apply anchored_determined
  · change u 0 - u 0 = 0
    exact sub_self _
  · rw [← balanced_homotopy₁]
    have h : (collapseMany (R := ℝ) 0 filled m).f₁ ((graph (0+m)).deltaOver u) = 0 := by
      have hh := LinearMap.congr_fun (collapseMany (R := ℝ) 0 filled m).map₀ u
      change (graph 0).deltaOver ((collapseMany (R := ℝ) 0 filled m).f₀ u) =
        (collapseMany (R := ℝ) 0 filled m).f₁ ((graph (0+m)).deltaOver u) at hh
      rw [← hh]
      funext i
      rcases i with i | ⟨⟩
      · exact i.elim0
      · exact sub_self _
    have hconst : (graph (0+m)).deltaOver (fun _ => u 0) = 0 := by
      funext i
      exact sub_self _
    rw [map_sub, hconst, h, map_zero, sub_zero]

theorem balanced_h1 (m : ℕ) (filled : Bool) :
    ((collapseMany (R := ℝ) 0 filled m).h1).comp (balanced m filled).h1 = LinearMap.id ∧
      ((balanced m filled).h1).comp (collapseMany (R := ℝ) 0 filled m).h1 = LinearMap.id := by
  constructor
  · rw [← OverlapComplex.Hom.h1_comp, ← OverlapComplex.Hom.h1_id]
    apply OverlapComplex.Hom.h1_homotopic _ _ 0 0
    apply LinearMap.ext
    intro e
    have h : (collapseMany (R := ℝ) 0 filled m).f₁ (balanced₁ m e) - e = 0 := by
      rw [balanced_retraction, sub_self]
    simpa only [OverlapComplex.Hom.comp, OverlapComplex.Hom.id, balanced,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.add_apply,
      LinearMap.zero_apply, map_zero, add_zero] using h
  · rw [← OverlapComplex.Hom.h1_comp, ← OverlapComplex.Hom.h1_id]
    symm
    apply OverlapComplex.Hom.h1_homotopic _ _ (balancedHomotopy m filled) 0
    apply LinearMap.ext
    intro e
    exact (balanced_homotopy₁ m filled e).trans (add_zero _).symm

theorem potential_bound (m : ℕ) (e : Edges m ℝ) {ε : ℝ}
    (h : Uniform e ε) (j : Fin (m+1)) :
    ‖potential m e j‖ ≤ (j.val : ℝ) * ε := by
  unfold potential
  apply (norm_sum_le ..).trans
  calc
    (∑ k ∈ Finset.range j.val, ‖edgeValue m e k‖) ≤ ∑ _k ∈ Finset.range j.val, ε := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k < m := by
        have hj := j.isLt
        have hkj := Finset.mem_range.mp hk
        omega
      simpa only [edgeValue, dite_eq_left hk'] using h (.inl ⟨k,hk'⟩)
    _ = _ := by simp

theorem normalized_homotopy_bound (m : ℕ) (filled : Bool) (e : Edges (0+m) ℝ) {ε : ℝ}
    (h : Weighted (fun _ => 1 / (m+1)) e ε) (j : Fin (0+m+1)) :
    ‖balancedHomotopy m filled e j‖ ≤ 2 * ε := by
  have hm : 0 < (m+1 : ℝ) := by positivity
  have hu := (normalized_transport m filled).1 e h
  have hs := balanced_unweighted m _ hu
  have ht : Uniform (e - balanced₁ m ((collapseMany (R := ℝ) 0 filled m).f₁ e))
      (2 * ε / (m+1)) := by
    intro i
    have he := h i
    have hb := hs i
    change ‖e i - balanced₁ m ((collapseMany (R := ℝ) 0 filled m).f₁ e) i‖ ≤ _
    refine (norm_sub_le _ _).trans ((add_le_add he hb).trans_eq ?_)
    ring
  have hj : (j.val : ℝ) ≤ (m+1 : ℝ) := by
    have hk := j.isLt
    exact_mod_cast (Nat.le_of_lt (by simpa using hk : j.val < m+1))
  have he : 0 ≤ ε := by
    have hh := (norm_nonneg _).trans (h (.inr ()))
    exact nonneg_of_mul_nonneg_right hh (by positivity)
  have hp := potential_bound (0+m) _ ht j
  change ‖potential (0+m) (e - balanced₁ m ((collapseMany (R := ℝ) 0 filled m).f₁ e)) j‖ ≤ _
  exact hp.trans ((mul_le_mul_of_nonneg_right hj (by positivity)).trans_eq (by field_simp))

end Incidence.AffineGraph.Cycle
