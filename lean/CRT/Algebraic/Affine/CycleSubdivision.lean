module

public import CRT.Algebraic.Affine.CycleCorrection
public import CRT.Algebraic.Deformation.Lifting.OverlapMaps

@[expose] public section

namespace Incidence.AffineGraph.Cycle

open Linearized
open scoped BigOperators

variable {R : Type*} [CommRing R]

def extend {M : Type*} {n : ℕ} (a : M) (f : Fin n → M) (i : Fin (n + 1)) : M :=
  Fin.lastCases a f i

@[simp] theorem extend_last {M : Type*} {n : ℕ} (a : M) (f : Fin n → M) :
    extend a f (Fin.last n) = a := by simp [extend]

@[simp] theorem extend_castSucc {M : Type*} {n : ℕ} (a : M) (f : Fin n → M) (i : Fin n) :
    extend a f i.castSucc = f i := by simp [extend]

/-- Subdivide the closing edge, introducing the last vertex. -/
def collapse₀ (n : ℕ) : Vertices (n + 1) R →ₗ[R] Vertices n R where
  toFun x j := x j.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def section₀ (n : ℕ) : Vertices n R →ₗ[R] Vertices (n + 1) R where
  toFun x := extend (x 0) x
  map_add' x y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' a x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

def collapse₁ (n : ℕ) : Edges (n + 1) R →ₗ[R] Edges n R where
  toFun e := Sum.elim (fun i => e (.inl i.castSucc)) (fun _ => e (.inl (Fin.last n)) + e (.inr ()))
  map_add' x y := by funext i; cases i <;> simp; abel
  map_smul' a x := by funext i; cases i <;> simp [mul_add]

def section₁ (n : ℕ) : Edges n R →ₗ[R] Edges (n + 1) R where
  toFun e := Sum.elim (extend (e (.inr ())) (fun i => e (.inl i))) (fun _ => 0)
  map_add' x y := by
    funext i
    rcases i with i | _
    · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    · simp
  map_smul' a x := by
    funext i
    rcases i with i | _
    · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    · simp

theorem collapse_square₀ (n : ℕ) :
    ((graph n).deltaOver (R := R)).comp (collapse₀ n) =
      (collapse₁ n).comp (graph (n + 1)).deltaOver := by
  apply LinearMap.ext
  intro x
  funext i
  rcases i with i | ⟨⟩
  · rfl
  · change x 0 - x (Fin.last n).castSucc =
      x (Fin.last (n + 1)) - x (Fin.last n).castSucc + (x 0 - x (Fin.last (n + 1)))
    abel

theorem section_square₀ (n : ℕ) :
    ((graph (n + 1)).deltaOver (R := R)).comp (section₀ n) =
      (section₁ n).comp (graph n).deltaOver := by
  apply LinearMap.ext
  intro x
  funext i
  rcases i with i | ⟨⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · change extend (x 0) x (Fin.last (n + 1)) -
        extend (x 0) x (Fin.last n).castSucc =
        extend (x 0 - x (Fin.last n)) (fun j : Fin n => x j.succ - x j.castSucc) (Fin.last n)
      simp
    · change extend (x 0) x j.succ.castSucc - extend (x 0) x j.castSucc.castSucc =
        extend (x 0 - x (Fin.last n)) (fun j : Fin n => x j.succ - x j.castSucc) j.castSucc
      simp only [extend_castSucc]
  · change extend (x 0) x (0 : Fin (n+2)) - extend (x 0) x (Fin.last (n+1)) = 0
    change extend (x 0) x (0 : Fin (n+1)).castSucc - extend (x 0) x (Fin.last (n+1)) = 0
    rw [extend_castSucc _ _ (0 : Fin (n + 1)), extend_last, sub_self]

theorem collapse_total (n : ℕ) (e : Edges (n + 1) R) :
    total n (collapse₁ n e) = total (n + 1) e := by
  change (∑ i : Fin n, e (.inl i.castSucc)) + (e (.inl (Fin.last n)) + e (.inr ())) =
    (∑ i : Fin (n + 1), e (.inl i)) + e (.inr ())
  rw [Fin.sum_univ_castSucc]
  abel

theorem section_total (n : ℕ) (e : Edges n R) : total (n + 1) (section₁ n e) = total n e := by
  change (∑ i : Fin (n + 1), extend (e (.inr ())) (fun j => e (.inl j)) i) + 0 =
    (∑ i : Fin n, e (.inl i)) + e (.inr ())
  rw [Fin.sum_univ_castSucc]
  simp

def collapse (n : ℕ) (filled : Bool) : OverlapComplex.Hom
    (overlap (R := R) (n + 1) filled) (overlap (R := R) n filled) where
  f₀ := collapse₀ n
  f₁ := collapse₁ n
  f₂ := LinearMap.id
  map₀ := collapse_square₀ n
  map₁ := by
    apply LinearMap.ext
    intro e
    cases filled
    · rfl
    · exact collapse_total n e

def sectionMap (n : ℕ) (filled : Bool) : OverlapComplex.Hom
    (overlap (R := R) n filled) (overlap (R := R) (n + 1) filled) where
  f₀ := section₀ n
  f₁ := section₁ n
  f₂ := LinearMap.id
  map₀ := section_square₀ n
  map₁ := by
    apply LinearMap.ext
    intro e
    cases filled
    · rfl
    · exact section_total n e

theorem collapse_section₀ (n : ℕ) (x : Vertices n R) : collapse₀ n (section₀ n x) = x := by
  funext i
  exact extend_castSucc _ _ _

theorem collapse_section₁ (n : ℕ) (e : Edges n R) : collapse₁ n (section₁ n e) = e := by
  funext i
  rcases i with i | ⟨⟩
  · exact extend_castSucc _ _ _
  · change extend (e (.inr ())) (fun j : Fin n => e (.inl j)) (Fin.last n) + 0 = e (.inr ())
    simp

/-- The homotopy corrects only the new vertex, using the negative of
the final subdivided-edge value. -/
def homotopy (n : ℕ) : Edges (n + 1) R →ₗ[R] Vertices (n + 1) R where
  toFun e := extend (-e (.inr ())) (fun _ => 0)
  map_add' e f := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [add_comm]
  map_smul' a e := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem homotopy_degree₀ (n : ℕ) (x : Vertices (n + 1) R) :
    x - section₀ n (collapse₀ n x) = homotopy n ((graph (n + 1)).deltaOver x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change x (Fin.last (n + 1)) - extend (x 0) (fun j => x j.castSucc) (Fin.last (n + 1)) =
      extend (-(x 0 - x (Fin.last (n + 1)))) (fun _ => 0) (Fin.last (n + 1))
    simp
  · change x j.castSucc - extend (x 0) (fun k => x k.castSucc) j.castSucc =
      extend (-(x 0 - x (Fin.last (n + 1)))) (fun _ => 0) j.castSucc
    simp

theorem homotopy_degree₁ (n : ℕ) (e : Edges (n + 1) R) :
    e - section₁ n (collapse₁ n e) = (graph (n + 1)).deltaOver (homotopy n e) := by
  funext i
  rcases i with i | ⟨⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · change e (.inl (Fin.last n)) -
        extend (e (.inl (Fin.last n)) + e (.inr ())) (fun j => e (.inl j.castSucc)) (Fin.last n) =
        extend (-e (.inr ())) (fun _ => 0) (Fin.last (n + 1)) -
        extend (-e (.inr ())) (fun _ => 0) (Fin.last n).castSucc
      simp
    · change e (.inl j.castSucc) -
        extend (e (.inl (Fin.last n)) + e (.inr ())) (fun j => e (.inl j.castSucc)) j.castSucc =
        extend (-e (.inr ())) (fun _ => 0) j.succ.castSucc -
        extend (-e (.inr ())) (fun _ => 0) j.castSucc.castSucc
      simp only [extend_castSucc, sub_self]
  · change e (.inr ()) - 0 =
      extend (-e (.inr ())) (fun _ => 0) (0 : Fin (n + 1)).castSucc -
      extend (-e (.inr ())) (fun _ => 0) (Fin.last (n + 1))
    rw [extend_castSucc, extend_last]
    simp

theorem subdivision_h1 (n : ℕ) (filled : Bool) :
    ((collapse (R := R) n filled).h1).comp (sectionMap n filled).h1 = LinearMap.id ∧
      ((sectionMap (R := R) n filled).h1).comp (collapse n filled).h1 = LinearMap.id := by
  constructor
  · rw [← OverlapComplex.Hom.h1_comp, ← OverlapComplex.Hom.h1_id]
    apply OverlapComplex.Hom.h1_homotopic _ _ 0 0
    apply LinearMap.ext
    intro e
    have he : collapse₁ n (section₁ n e) - e = (0 : Edges n R) := by
      rw [collapse_section₁, sub_self]
    simpa only [OverlapComplex.Hom.comp, OverlapComplex.Hom.id, collapse, sectionMap,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.add_apply,
      LinearMap.zero_apply, map_zero, add_zero] using he
  · rw [← OverlapComplex.Hom.h1_comp, ← OverlapComplex.Hom.h1_id]
    symm
    apply OverlapComplex.Hom.h1_homotopic _ _ (homotopy n) 0
    apply LinearMap.ext
    intro e
    exact (homotopy_degree₁ n e).trans (add_zero _).symm

theorem collapse_bound (n : ℕ) (e : Edges (n + 1) ℝ) {ε : ℝ} (h : Uniform e ε) :
    Uniform (collapse₁ n e) (2 * ε) := by
  intro i
  rcases i with i | ⟨⟩
  · have he : 0 ≤ ε := (norm_nonneg _).trans (h (.inr ()))
    exact (h (.inl i.castSucc)).trans (by linarith)
  · change ‖e (.inl (Fin.last n)) + e (.inr ())‖ ≤ _
    exact (norm_add_le _ _).trans ((add_le_add (h _) (h _)).trans_eq (by ring))

theorem section_bound (n : ℕ) (e : Edges n ℝ) {ε : ℝ} (h : Uniform e ε) :
    Uniform (section₁ n e) ε := by
  intro i
  rcases i with i | ⟨⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [section₁] using h (.inr ())
    · simpa [section₁] using h (.inl j)
  · change ‖(0 : ℝ)‖ ≤ ε
    rw [norm_zero]
    exact (norm_nonneg _).trans (h (.inr ()))

/-- An anchored correction may use old vertex coordinates through k.
The chosen section copies the zero anchor into the new vertex. -/
def anchoredBudget (n k : ℕ) : Submodule R (Vertices n R) where
  carrier := {x | x 0 = 0 ∧ ∀ j, k < j.val → x j = 0}
  zero_mem' := ⟨rfl, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx, hxx⟩ ⟨hy, hyy⟩
    exact ⟨by simp [hx, hy], fun j hj => by simp [hxx j hj, hyy j hj]⟩
  smul_mem' := by
    rintro a x ⟨hx, hxx⟩
    exact ⟨by simp [hx], fun j hj => by simp [hxx j hj]⟩

theorem section_budget (n k : ℕ) {x : Vertices n R} (h : x ∈ anchoredBudget n k) :
    section₀ n x ∈ anchoredBudget (n + 1) k := by
  have hx : x 0 = 0 ∧ ∀ j, k < j.val → x j = 0 := h
  refine ⟨?_, ?_⟩
  · change extend (x 0) x (0 : Fin (n + 1)).castSucc = 0
    rw [extend_castSucc, hx.1]
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · intro _
      change extend (x 0) x (Fin.last (n + 1)) = 0
      rw [extend_last, hx.1]
    · intro hi
      change extend (x 0) x i.castSucc = 0
      rw [extend_castSucc]
      exact hx.2 i hi

theorem collapse_budget (n k : ℕ) {x : Vertices (n + 1) R} (h : x ∈ anchoredBudget (n + 1) k) :
    collapse₀ n x ∈ anchoredBudget n k := by
  have hx : x 0 = 0 ∧ ∀ j, k < j.val → x j = 0 := h
  exact ⟨hx.1, fun j hj => hx.2 j.castSucc hj⟩

theorem section_repair (n k : ℕ) (u : Vertices n ℝ) (hu : u ∈ anchoredBudget n k)
    (e : Edges n ℝ) {ε : ℝ} (h : Uniform (e - (graph n).deltaOver u) ε) :
    section₀ n u ∈ anchoredBudget (n + 1) k ∧
      Uniform (section₁ n e - (graph (n + 1)).deltaOver (section₀ n u)) ε := by
  refine ⟨section_budget n k hu, ?_⟩
  have he := LinearMap.congr_fun (section_square₀ (R := ℝ) n) u
  change (graph (n + 1)).deltaOver (section₀ n u) = section₁ n ((graph n).deltaOver u) at he
  rw [he, ← map_sub]
  exact section_bound n _ h

end Incidence.AffineGraph.Cycle
