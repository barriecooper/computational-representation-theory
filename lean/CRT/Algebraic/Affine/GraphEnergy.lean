module

public import CRT.Algebraic.Affine.WeightedRepair

/-!
# Weighted energy and the incidence adjoint
Use the energy identity to detect the Laplacian kernel.
-/

@[expose] public section

namespace Incidence.AffineGraph

open scoped BigOperators

noncomputable section

/-- Diagonal coordinate pairing. Positivity of the weights is a separate
hypothesis, so the same expression also covers deletion at weight zero. -/
def pairing {I : Type} [Fintype I] (w x y : I → ℝ) : ℝ :=
  ∑ i, w i * x i * y i

theorem pairing_nonneg {I : Type} [Fintype I] (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ pairing w x x := by
  apply Finset.sum_nonneg
  intro i _
  have h := mul_nonneg (hw i) (mul_self_nonneg (x i))
  simpa only [mul_assoc] using h

theorem pairing_self_zero {I : Type} [Fintype I] (w x : I → ℝ) (hw : ∀ i, 0 < w i) :
    pairing w x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
      have h := mul_nonneg (hw j).le (mul_self_nonneg (x j))
      simpa only [mul_assoc] using h)).mp h i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with hz | hz
    · exact (mul_eq_zero.mp hz).resolve_left (hw i).ne'
    · exact hz
  · rintro rfl
    simp [pairing]

theorem pairing_symm {I : Type} [Fintype I] (w x y : I → ℝ) :
    pairing w x y = pairing w y x := by
  unfold pairing
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pairing_add_right {I : Type} [Fintype I] (w x y z : I → ℝ) :
    pairing w x (y+z) = pairing w x y + pairing w x z := by
  simp [pairing, mul_add, Finset.sum_add_distrib]

theorem pairing_sub_right {I : Type} [Fintype I] (w x y z : I → ℝ) :
    pairing w x (y-z) = pairing w x y - pairing w x z := by
  simp [pairing, mul_sub, Finset.sum_sub_distrib]

theorem pairing_pythagoras {I : Type} [Fintype I] (w x y : I → ℝ) (h : pairing w x y = 0) :
    pairing w (x+y) (x+y) = pairing w x x + pairing w y y := by
  have hs : pairing w y x = 0 := (pairing_symm w y x).trans h
  rw [pairing_add_right, pairing_symm w (x+y) x, pairing_symm w (x+y) y,
    pairing_add_right, pairing_add_right, h, hs, add_zero, zero_add]

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- Sum the squared signed rises with conductance weights, once per edge. -/
def Graph.energy (conductance : E → ℝ) (x : V → ℝ) : ℝ :=
  pairing conductance (G.deltaOver x) (G.deltaOver x)

/-- Signed endpoint accumulation. Loops cancel and parallel edges remain
separate sum terms. Division by the vertex mass gives the weighted adjoint. -/
def Graph.incidenceAdjoint [DecidableEq V] (mass : V → ℝ) (conductance : E → ℝ)
    (e : E → ℝ) (v : V) : ℝ :=
  (∑ i : E, ((if G.target i = v then conductance i * e i else 0) -
    (if G.source i = v then conductance i * e i else 0))) / mass v

theorem Graph.adjoint_pairing [DecidableEq V] (mass : V → ℝ) (w : E → ℝ)
    (hm : ∀ v, mass v ≠ 0) (u : V → ℝ) (e : E → ℝ) :
    pairing mass u (G.incidenceAdjoint mass w e) = pairing w (G.deltaOver u) e := by
  unfold pairing Graph.incidenceAdjoint
  calc
    _ = ∑ v : V, ∑ i : E, u v *
        ((if G.target i = v then w i * e i else 0) -
         (if G.source i = v then w i * e i else 0)) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.mul_sum]
      field_simp [hm v]
    _ = ∑ i : E, ∑ v : V, u v *
        ((if G.target i = v then w i * e i else 0) -
         (if G.source i = v then w i * e i else 0)) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      change _ = w i * (u (G.target i) - u (G.source i)) * e i
      ring

/-- Positive mass-normalised stiffness operator. Heat evolution uses its
negative, restricted to the free rows after fixing boundary data. -/
def Graph.laplacian [DecidableEq V] (mass : V → ℝ) (w : E → ℝ) (u : V → ℝ) : V → ℝ :=
  G.incidenceAdjoint mass w (G.deltaOver u)

theorem Graph.laplacian_energy [DecidableEq V] (mass : V → ℝ) (w : E → ℝ)
    (hm : ∀ v, mass v ≠ 0) (u : V → ℝ) :
    pairing mass u (G.laplacian mass w u) = G.energy w u :=
  G.adjoint_pairing mass w hm u (G.deltaOver u)

theorem Graph.laplacian_kernel [DecidableEq V] (mass : V → ℝ) (w : E → ℝ)
    (hm : ∀ v, mass v ≠ 0) (hw : ∀ i, 0 < w i) (u : V → ℝ) :
    G.laplacian mass w u = 0 ↔ G.deltaOver u = 0 := by
  constructor
  · intro h
    apply (pairing_self_zero _ _ hw).mp
    have he := G.laplacian_energy mass w hm u
    rw [h] at he
    simpa [pairing, Graph.energy] using he.symm
  · intro h
    rw [Graph.laplacian, h]
    funext v
    simp [Graph.incidenceAdjoint]

/-- A coercive model with a genuine kernel of constants and the exact
positive eigenvalue on its mass-orthogonal complement. -/
def oneEdge : Graph Bool Unit := ⟨fun _ => false, fun _ => true⟩

theorem oneEdge_laplacian (w : ℝ) (x : Bool → ℝ) (h : x false + x true = 0) :
    oneEdge.laplacian (fun _ => 1) (fun _ => w) x = (2*w) • x := by
  have hz : x true = -x false := by linarith
  funext v
  cases v <;>
    simp [Graph.laplacian, Graph.incidenceAdjoint, Graph.deltaOver, oneEdge, hz] <;> ring

theorem oneEdge_coercive (w : ℝ) (x : Bool → ℝ) (h : x false + x true = 0) :
    oneEdge.energy (fun _ => w) x = 2*w * pairing (fun _ => 1) x x := by
  have he := oneEdge.laplacian_energy (fun _ => 1) (fun _ => w) (fun _ => one_ne_zero) x
  rw [oneEdge_laplacian w x h] at he
  rw [← he, pairing, pairing, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  change 1 * x v * (2*w*x v) = 2*w*(1*x v*x v)
  ring

end

end Incidence.AffineGraph
