module

public import CRT.Algebraic.Deformation.Lifting.BranchFold

/-! # Retaining a separate edge while identifying sources

Use an auxiliary sink with two incoming arrows. Subtract the split column
from its partner and scale away the split column and auxiliary row. A large
common load on the two arrows becomes exactly the independent edge.
Only represented lists need converge in `moving`.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Branch
open Matrix Module RegularShear Filter Topology
variable {t m k : ℕ}

/-- A second limit of transported lists. Neither the transports nor their
input lists need limits or uniform bounds. -/
theorem moving {n r : ℕ} (X : ℂ → Fin k → Sq n) (hc : Continuous X)
    (h : ∀ z : ℂ, z ≠ 0 → ∃ (T : Fin k → Sq n) (P Q : Sq n),
      T ∈ budget true n k r ∧ ∀ l, P * T l * Q = X z l) :
    X 0 ∈ budget true n k r := by
  change X 0 ∈ closure (programs n k r)
  rw [← closure_closure]
  apply mem_closure_of_tendsto (hc.continuousWithinAt (s := {0}ᶜ) (x := 0))
  filter_upwards [self_mem_nhdsWithin] with z hz
  obtain ⟨T,P,Q,w,e⟩ := h z hz
  rw [← funext e]
  exact transport_budget P Q (limit := true) (T := T) w

/-- A source i to be absorbed into a, and the auxiliary sink j.
The pulse loads both arrows to j and no others. -/
structure Port (H : Diagram t m) where
  split : Fin t
  anchor : Fin t
  sink : Fin t
  distinct : split ≠ anchor
  split_src : ∀ e, split ≠ H.dst e
  anchor_src : ∀ e, anchor ≠ H.dst e
  terminal : ∀ e, sink ≠ H.src e
  apart : split ≠ sink
  away : anchor ≠ sink
  pulse : Fin t → ℂ
  load : arrows H (diff H pulse) = single sink split 1 + single sink anchor 1

namespace Port
variable {H : Diagram t m} (c : Port H)

/-- Subtract the split column from the anchor. -/
def shear : Sq t := 1 - single c.split c.anchor 1

private def undoShear : Sq t := 1 + single c.split c.anchor 1

/-- Retain an entry with factor z exactly at the selected index. -/
def mask (i : Fin t) (z : ℂ) (x : Fin t) := if x = i then z else 1

/-- Polynomial part of the moving transport on the radical. -/
def curve (p : Fin t → ℂ) (z : ℂ) :=
  diagonal (mask c.sink z) * (arrows H (diff H p) * c.shear) * diagonal (mask c.split z)

private def scale (z : ℂ) (x : Fin t) :=
  if x = c.split then z else if x = c.sink then z⁻¹ else 1

private def L (z : ℂ) := diagonal (c.scale z⁻¹) * c.undoShear
private def R (z : ℂ) := c.shear * diagonal (c.scale z)

private theorem cancel (z : ℂ) (hz : z ≠ 0) : c.L z * c.R z = 1 := by
  have u : c.undoShear * c.shear = 1 := by
    simp [undoShear,shear,Matrix.add_mul,Matrix.mul_sub,c.distinct.symm]
  rw [L,R,← Matrix.mul_assoc,Matrix.mul_assoc _ c.undoShear,u,mul_one,
    diagonal_mul_diagonal]
  ext x y
  by_cases e : x = y
  · subst y; simp only [diagonal_apply_eq,Matrix.one_apply_eq,scale];split_ifs <;> simp [hz]
  simp [e]

private theorem base (p : Fin t → ℂ) (z : ℂ) :
    c.L z * arrows H (diff H p) * c.R z = c.curve p z := by
  let A := arrows H (diff H p)
  have row (x : Fin t) (e : ∀ l, x ≠ H.dst l) (y) : A x y = 0 := by
    by_contra h
    obtain ⟨l,r,_⟩ := locate H h
    exact e l r.symm
  have col (x) : A x c.sink = 0 := by
    by_contra h
    obtain ⟨l,_,r,_⟩ := locate H h
    exact c.terminal l r.symm
  have u : c.undoShear * A = A := by
    rw [undoShear,Matrix.add_mul,one_mul]
    ext x y
    by_cases e : x = c.split
    · subst x; simp [row _ c.anchor_src]
    simp [e]
  change c.L z * A * c.R z = diagonal _ * (A * c.shear) * diagonal _
  rw [L,R,Matrix.mul_assoc _ c.undoShear,u,← Matrix.mul_assoc,Matrix.mul_assoc _ A]
  ext x y
  simp only [mul_diagonal,diagonal_mul,shear,Matrix.mul_sub,mul_one,Matrix.sub_apply]
  by_cases b : y = c.sink
  · subst y; simp [col,c.away.symm]
  by_cases a : x = c.split
  · subst x
    simp [row _ c.split_src,Matrix.mul_apply]
  simp [scale,mask,a,b]

private theorem boost (z : ℂ) :
    c.L z * arrows H (diff H c.pulse) * c.R z =
      (z*z) • single c.sink c.split (1 : ℂ) := by
  rw [c.base,curve,c.load]
  have e : (single c.sink c.split 1 + single c.sink c.anchor 1) * c.shear =
      single c.sink c.split 1 := by
    simp [shear,Matrix.mul_sub,Matrix.add_mul,c.distinct.symm]
  rw [e]
  ext x y
  simp only [mul_diagonal,diagonal_mul,single_apply,Matrix.smul_apply,smul_eq_mul]
  split
  next h => obtain ⟨rfl,rfl⟩ := h; simp [mask]
  simp

/-- All potentials and independent edge loads share one pair of moving
frames. The scalar is preserved exactly before passing to the limit. -/
theorem coupled (d w : Fin k → ℂ) (p : Fin k → Fin t → ℂ) :
    (fun l => dup (d l • (1 : Sq t) + c.curve (p l) 0 +
      w l • single c.sink c.split 1)) ∈ budget true (t+t) k t := by
  let X := fun (z : ℂ) l => dup (d l • (1 : Sq t) + c.curve (p l) z +
    w l • single c.sink c.split 1)
  apply moving X
  · have cont (i : Fin t) : Continuous (fun z => mask i z) := by
      apply continuous_pi
      intro x
      by_cases h : x = i <;> simp [mask,h,continuous_const,continuous_id']
    unfold X curve
    fun_prop
  intro z hz
  let q := fun l => p l + (w l / (z*z)) • c.pulse
  let u : Fin k → Fin (m+1) → ℂ := fun l => Fin.cons (α := fun _ => ℂ) (d l) (diff H (q l))
  refine ⟨_,dup (c.L z),dup (c.R z),compatible H u
    (fun l => (balancedIff H _).mpr ⟨q l,by ext;simp [u,edges]⟩),fun l => ?_⟩
  rw [repeatAct,dup_mul,dup_mul]
  have a : (rep H).act (u l) = d l • (1 : Sq t) + arrows H (diff H (q l)) := by
    change u l 0 • (1 : Sq t) + arrows H (edges (u l)) = _
    simp [u,show edges (u l) = diff H (q l) by ext;simp [u,edges]]
  rw [a]
  simp only [q,map_add,map_smul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_one,c.cancel z hz,c.base (p l),c.boost,smul_smul,
    div_mul_cancel₀ _ (mul_ne_zero hz hz),← add_assoc]
  simp only [X,map_add,map_smul]

end Port
end Incidence.BilinearTensor.Branch
