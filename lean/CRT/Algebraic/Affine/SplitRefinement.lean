module

public import CRT.Algebraic.Affine.CycleHarmonic

@[expose] public section

namespace Incidence.AffineGraph.Cycle

open Linearized
open scoped BigOperators

noncomputable section

def splitLength {n : ℕ} (l : Edges n ℝ) (a b : ℝ) : Edges (n+1) ℝ :=
  Sum.elim (extend a fun j => l (.inl j)) fun _ => b

/-- The inserted vertex interpolates along the oriented closing edge. -/
def splitVertex (n : ℕ) (r : ℝ) : Vertices n ℝ →ₗ[ℝ] Vertices (n+1) ℝ where
  toFun x := extend (x (Fin.last n) + r*(x 0-x (Fin.last n))) x
  map_add' x y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
      ring
    · simp
  map_smul' c x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
      ring
    · simp

def splitEdge (n : ℕ) (r : ℝ) : Edges n ℝ →ₗ[ℝ] Edges (n+1) ℝ where
  toFun e := Sum.elim (extend (r*e (.inr ())) fun j => e (.inl j)) (fun _ => (1-r)*e (.inr ()))
  map_add' x y := by
    funext i
    rcases i with i | ⟨⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [mul_add]
    · simp [mul_add]
  map_smul' c x := by
    funext i
    rcases i with i | ⟨⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
        ring
      · simp
    · simp
      ring

theorem split_differential (n : ℕ) (r : ℝ) (x : Vertices n ℝ) :
    (graph (n+1)).deltaOver (splitVertex n r x) = splitEdge n r ((graph n).deltaOver x) := by
  funext i
  rcases i with i | ⟨⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · change extend _ x (Fin.last (n+1)) - extend _ x (Fin.last n).castSucc =
        extend (r*(x 0-x (Fin.last n))) (fun j : Fin n => x j.succ-x j.castSucc) (Fin.last n)
      simp
    · change extend _ x j.succ.castSucc - extend _ x j.castSucc.castSucc =
        extend _ (fun j : Fin n => x j.succ-x j.castSucc) j.castSucc
      rw [extend_castSucc, extend_castSucc, extend_castSucc]
  · let u := x (Fin.last n) + r*(x 0-x (Fin.last n))
    change extend u x (0 : Fin (n+1)).castSucc - extend u x (Fin.last (n+1)) =
      (1-r)*(x 0-x (Fin.last n))
    rw [extend_castSucc, extend_last]
    dsimp [u]
    ring

theorem split_retract (n : ℕ) (r : ℝ) (e : Edges n ℝ) :
    collapse₁ n (splitEdge n r e) = e := by
  funext i
  rcases i with j | ⟨⟩
  · exact extend_castSucc _ _ j
  · change extend (r*e (.inr ())) _ (Fin.last n) + (1-r)*e (.inr ()) = e (.inr ())
    rw [extend_last]
    ring

def split (n : ℕ) (r : ℝ) (filled : Bool) :
    OverlapComplex.Hom (overlap (R := ℝ) n filled) (overlap (R := ℝ) (n+1) filled) where
  f₀ := splitVertex n r
  f₁ := splitEdge n r
  f₂ := LinearMap.id
  map₀ := LinearMap.ext (split_differential n r)
  map₁ := by
    apply LinearMap.ext
    intro e
    cases filled
    · rfl
    · change total (n+1) (splitEdge n r e) = total n e
      rw [← collapse_total n, split_retract]

theorem split_adjoint {n : ℕ} (l : Edges n ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hl : l (.inr ()) = a+b) (x : Edges n ℝ) (y : Edges (n+1) ℝ) :
    edgePair (splitLength l a b) (splitEdge n (a/(a+b)) x) y =
      edgePair l x (collapse₁ n y) := by
  have hab : a+b ≠ 0 := (add_pos ha hb).ne'
  simp only [edgePair, pairing, Fintype.sum_sum_type, Fin.sum_univ_castSucc, Fintype.sum_unique]
  change (∑ j : Fin n, (extend a _ j.castSucc)⁻¹ *
    extend _ (fun i : Fin n => x (.inl i)) j.castSucc * y (.inl j.castSucc)) +
      (extend a _ (Fin.last n))⁻¹ * extend _ (fun i : Fin n => x (.inl i)) (Fin.last n) *
        y (.inl (Fin.last n)) + b⁻¹ * ((1-a/(a+b))*x (.inr ())) * y (.inr ()) =
    (∑ j : Fin n, (l (.inl j))⁻¹ * x (.inl j) * y (.inl j.castSucc)) +
      (l (.inr ()))⁻¹ * x (.inr ()) * (y (.inl (Fin.last n)) + y (.inr ()))
  simp only [extend_last, extend_castSucc, hl]
  field_simp [ha.ne', hb.ne', hab]
  ring

theorem split_isometry {n : ℕ} (l : Edges n ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hl : l (.inr ()) = a+b) (x : Edges n ℝ) :
    edgeEnergy (splitLength l a b) (splitEdge n (a/(a+b)) x) = edgeEnergy l x := by
  unfold edgeEnergy
  rw [split_adjoint l a b ha hb hl, split_retract]

/-- The homotopy is supported at the inserted vertex and uses the difference
between the fine integral and the proportionally reconstructed one. -/
def splitHomotopy (n : ℕ) (r : ℝ) : Edges (n+1) ℝ →ₗ[ℝ] Vertices (n+1) ℝ where
  toFun e := extend (e (.inl (Fin.last n)) - r*(e (.inl (Fin.last n))+e (.inr ()))) (fun _ => 0)
  map_add' x y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
      ring
    · simp
  map_smul' c x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
      ring
    · simp

theorem split_homotopy₀ (n : ℕ) (r : ℝ) (x : Vertices (n+1) ℝ) :
    x - splitVertex n r (collapse₀ n x) = splitHomotopy n r ((graph (n+1)).deltaOver x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change x (Fin.last (n+1)) - extend _ (fun j => x j.castSucc) (Fin.last (n+1)) =
      extend (x (Fin.last (n+1)) - x (Fin.last n).castSucc -
        r*(x (Fin.last (n+1)) - x (Fin.last n).castSucc + (x 0 - x (Fin.last (n+1)))))
        (fun _ => 0) (Fin.last (n+1))
    rw [extend_last, extend_last]
    change x (Fin.last (n+1)) - (x (Fin.last n).castSucc +
        r*(x 0-x (Fin.last n).castSucc)) = _
    ring
  · change x j.castSucc - extend _ (fun i => x i.castSucc) j.castSucc =
      extend _ (fun _ => 0) j.castSucc
    rw [extend_castSucc, extend_castSucc, sub_self]

theorem split_homotopy₁ (n : ℕ) (r : ℝ) (e : Edges (n+1) ℝ) :
    e - splitEdge n r (collapse₁ n e) = (graph (n+1)).deltaOver (splitHomotopy n r e) := by
  let d := e (.inl (Fin.last n)) + e (.inr ())
  let u := e (.inl (Fin.last n)) - r*d
  funext i
  rcases i with i | ⟨⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · change e (.inl (Fin.last n)) -
        extend (r*d) (fun j => e (.inl j.castSucc)) (Fin.last n) =
        extend u (fun _ => 0) (Fin.last (n+1)) - extend u (fun _ => 0) (Fin.last n).castSucc
      rw [extend_last, extend_last, extend_castSucc, sub_zero]
    · change e (.inl j.castSucc) - extend (r*d) (fun j => e (.inl j.castSucc)) j.castSucc =
        extend u (fun _ => 0) j.succ.castSucc - extend u (fun _ => 0) j.castSucc.castSucc
      rw [extend_castSucc, extend_castSucc, extend_castSucc, sub_self, sub_self]
  · change e (.inr ())-(1-r)*d =
      extend u (fun _ => 0) (0 : Fin (n+1)).castSucc - extend u (fun _ => 0) (Fin.last (n+1))
    rw [extend_castSucc, extend_last]
    dsimp [u,d]
    ring

theorem split_harmonic {n : ℕ} (l : Edges n ℝ) (a b : ℝ)
    (hl : l (.inr ()) = a+b) (h : a+b ≠ 0) (s : ℝ) :
    splitEdge n (a/(a+b)) (harmonic l s) = harmonic (splitLength l a b) s := by
  have ht : total (n+1) (splitLength l a b) = total n l := by
    rw [← collapse_total n]
    congr 1
    funext i
    rcases i with j | ⟨⟩
    · exact extend_castSucc _ _ _
    · change extend a _ (Fin.last n) + b = _
      rw [extend_last, hl]
  have he : 1-a/(a+b) = b/(a+b) := by
    field_simp [h]
    ring
  funext i
  rcases i with i | ⟨⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · change extend (a/(a+b)*(s/total n l*l (.inr ()))) _ (Fin.last n) =
        s / total (n+1) (splitLength l a b) * extend a _ (Fin.last n)
      rw [extend_last, extend_last, ht, hl]
      field_simp [h]
    · change extend _ (fun i => harmonic l s (.inl i)) j.castSucc =
        s / total (n+1) (splitLength l a b) * extend a _ j.castSucc
      rw [extend_castSucc, extend_castSucc, ht]
      rfl
  · change (1-a/(a+b)) * (s/total n l*l (.inr ())) = s/total (n+1) (splitLength l a b)*b
    rw [he, ht, hl]
    field_simp [h]

/-- An anchored section supported on the first part and the metric section
have different behavior at the final new edge. -/
theorem split_moves_closing_support {n : ℕ} (r : ℝ) (hr : r ≠ 1)
    (e : Edges n ℝ) (he : e (.inr ()) ≠ 0) :
    splitEdge n r e (.inr ()) ≠ section₁ n e (.inr ()) := by
  change (1-r)*e (.inr ()) ≠ 0
  exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hr)) he


end

end Incidence.AffineGraph.Cycle
