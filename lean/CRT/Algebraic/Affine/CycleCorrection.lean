module

public import CRT.Algebraic.Affine.Interface
public import CRT.Algebraic.Deformation.Lifting.HigherDescent
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Recovering heights from directed rises

Cut the cycle at its distinguished last edge. Summing along the remaining path fixes heights
up to the starting value. The omitted edge is now a test of consistency. For rises 1, 2, c
the path gives 0, 1, 3 and forces c = −3. The Cycle lab varies this last mark.
-/

@[expose] public section

namespace Incidence.AffineGraph

variable {R V E : Type*} [CommRing R]

/-- Apply the existing ordered graph endpoints over a supplied coefficient
ring. The specialization to the existing Boolean affine graph is definitional. -/
def Graph.deltaOver {V E : Type} (G : Graph V E) : (V → R) →ₗ[R] (E → R) where
  toFun x e := x (G.target e) - x (G.source e)
  map_add' x y := by
    funext e
    simp only [Pi.add_apply]
    abel
  map_smul' a x := by
    funext e
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sub]

theorem Graph.deltaOver_binary {V E : Type} (G : Graph V E) :
    G.deltaOver (R := F₂) = G.delta := rfl

namespace Cycle

open scoped BigOperators

/-- A path with n edges and one distinguished closing edge.
The n=0 cycle is a single loop. -/
abbrev Edge (n : ℕ) := Fin n ⊕ Unit
abbrev Vertices (n : ℕ) (R : Type*) := Fin (n + 1) → R
abbrev Edges (n : ℕ) (R : Type*) := Edge n → R

def graph (n : ℕ) : Graph (Fin (n + 1)) (Edge n) :=
  ⟨Sum.elim Fin.castSucc (fun _ => Fin.last n), Sum.elim Fin.succ (fun _ => 0)⟩

/-- Sum all path rises and the closing rise with the prescribed orientation. Subtracting any
potential difference leaves this observable unchanged. -/
def total (n : ℕ) : Edges n R →ₗ[R] R where
  toFun e := (∑ i : Fin n, e (.inl i)) + e (.inr ())
  map_add' e f := by simp only [Pi.add_apply, Finset.sum_add_distrib]; abel
  map_smul' a e := by simp only [Pi.smul_apply, RingHom.id_apply, smul_add, Finset.smul_sum]

theorem total_constant (n : ℕ) (r : R) :
    total n (fun _ => r) = (n + 1 : ℕ) • r := by
  simp [total, add_mul]

/-- A complete trip returns to the starting height. Each vertex contributes with both signs, so a
nonzero cycle total obstructs every global assignment. -/
theorem total_delta (n : ℕ) (x : Vertices n R) : total n ((graph n).deltaOver x) = 0 := by
  let v (i : ℕ) := x ⟨min i n, by omega⟩
  have hpath :
      (∑ i : Fin n, (x i.succ - x i.castSucc)) =
        ∑ i ∈ Finset.range n, (v (i + 1) - v i) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp [v]
    rfl
  change (∑ i : Fin n, (x i.succ - x i.castSucc)) + (x 0 - x (Fin.last n)) = 0
  rw [hpath, Finset.sum_range_sub]
  simp [v, Fin.last]

def edgeValue (n : ℕ) (e : Edges n R) (i : ℕ) : R :=
  if h : i < n then e (.inl ⟨i, h⟩) else 0

/-- Integrate along the path starting from the prescribed zero base vertex. -/
def potential (n : ℕ) (e : Edges n R) (j : Fin (n + 1)) : R :=
  ∑ i ∈ Finset.range j.val, edgeValue n e i

theorem potential_path (n : ℕ) (e : Edges n R) (i : Fin n) :
    (graph n).deltaOver (potential n e) (.inl i) = e (.inl i) := by
  change (∑ j ∈ Finset.range (i.val + 1), edgeValue n e j) -
    (∑ j ∈ Finset.range i.val, edgeValue n e j) = _
  rw [Finset.sum_range_succ, edgeValue, dite_eq_left i.isLt, add_sub_cancel_left]

/-- The closing rise of the integrated heights depends only on the path. Changing the closing
mark leaves those heights unchanged. -/
theorem potential_last (n : ℕ) (e : Edges n R) :
    potential n e (Fin.last n) = ∑ i : Fin n, e (.inl i) := by
  unfold potential
  change (∑ j ∈ Finset.range n, if h : j < n then e (.inl ⟨j,h⟩) else 0) = _
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [dite_eq_left i.isLt]

/-- Zero total is sufficient as well as necessary. The path integral already fits each forward
edge, and this hypothesis supplies the last equation. -/
theorem potential_exact (n : ℕ) (e : Edges n R) (h : total n e = 0) :
    (graph n).deltaOver (potential n e) = e := by
  funext i
  rcases i with i | ⟨⟩
  · exact potential_path n e i
  · change potential n e 0 - potential n e (Fin.last n) = _
    rw [potential_last]
    have h0 : potential n e 0 = 0 := rfl
    change (∑ i : Fin n, e (.inl i)) + e (.inr ()) = 0 at h
    rw [h0, zero_sub]
    exact neg_eq_of_add_eq_zero_left (by rw [add_comm]; exact h)

/-- The kernel of the total consists exactly of gradients. Two edge lists of the same total
therefore differ by changing vertex heights. -/
theorem range_delta (n : ℕ) : LinearMap.range ((graph n).deltaOver (R := R)) =
    LinearMap.ker (total n) := by
  ext e
  constructor
  · rintro ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (total_delta n x)
  · intro h
    exact ⟨potential n e, potential_exact n e (LinearMap.mem_ker.mp h)⟩

/-- The same cycle incidence with and without the triple (or face)
equation. The filled version records the oriented boundary of the face. -/
def overlap (n : ℕ) (filled : Bool) :
    Linearized.OverlapComplex R (Vertices n R) (Edges n R) R where
  d₀ := (graph n).deltaOver
  d₁ := if filled then total n else 0
  square := by
    apply LinearMap.ext
    intro x
    cases filled
    · rfl
    · exact total_delta n x

theorem filled_exact (n : ℕ) :
    LinearMap.range (overlap (R := R) n true).d₀ =
      LinearMap.ker (overlap (R := R) n true).d₁ := range_delta n

section Quantitative

def Uniform (e : Edges n ℝ) (ε : ℝ) : Prop := ∀ i, ‖e i‖ ≤ ε

theorem total_bound (e : Edges n ℝ) {ε : ℝ} (h : Uniform e ε) :
    ‖total n e‖ ≤ (n + 1 : ℝ) * ε := by
  change ‖(∑ i : Fin n, e (.inl i)) + e (.inr ())‖ ≤ _
  have hsum : ‖∑ i : Fin n, e (.inl i)‖ ≤ n * ε :=
    (norm_sum_le _ _).trans (by simpa using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => h (.inl i)))
  exact (norm_add_le _ _).trans ((add_le_add hsum (h (.inr ()))).trans_eq (by ring))

noncomputable def mean (e : Edges n ℝ) : ℝ := total n e / (n + 1 : ℝ)

theorem central_potential (e : Edges n ℝ) :
    ∃ u : Vertices n ℝ, e - (graph n).deltaOver u = fun _ => mean e := by
  let c : Edges n ℝ := fun _ => mean e
  have hc : total n c = total n e := by
    change total n (fun _ => mean e) = _
    rw [total_constant, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mean]
    field_simp
  have hz : total n (e - c) = 0 := by rw [map_sub, hc, sub_self]
  exact ⟨potential n (e - c), by rw [potential_exact n _ hz]; abel⟩

/-- Sharp uniform residual with unrestricted vertex potentials. The
minimum is attained by distributing the invariant cycle sum equally. -/
theorem uniform_repair_iff (e : Edges n ℝ) (ε : ℝ) :
    (∃ u : Vertices n ℝ, Uniform (e - (graph n).deltaOver u) ε) ↔ ‖mean e‖ ≤ ε := by
  constructor
  · rintro ⟨u, hu⟩
    have h := total_bound _ hu
    rw [map_sub, total_delta, sub_zero] at h
    have hp : 0 < (n + 1 : ℝ) := by positivity
    rw [mean, norm_div, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
    simpa only [mul_comm] using h
  · intro h
    obtain ⟨u, hu⟩ := central_potential e
    exact ⟨u, fun i => by rw [hu]; exact h⟩

end Quantitative

end Cycle

end Incidence.AffineGraph
