module

public import CRT.Algebraic.Deformation.Lifting.BranchCoupling
public import CRT.Algebraic.Deformation.Lifting.BranchDeletion

/-! # The matched path and hexagon with a separate edge

The auxiliary graph adds 07 to the path. See `cycleMinimum` for the
unrestricted minimum of the doubled full list on sixteen inputs.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Branch.Matched
open Matrix Module RegularShear

/-- The alternating orientation of the eight-vertex path. -/
def path : Diagram 8 7 where
  src := ![0,2,2,4,4,6,6]
  dst := ![1,1,3,3,5,5,7]
  apart := by decide
  simple := by decide

/-- Replace 65 by 05. The last arrow is still 67. -/
def cycle : Diagram 8 7 where
  src := ![0,2,2,4,4,0,6]
  dst := ![1,1,3,3,5,5,7]
  apart := by decide
  simple := by decide

/-- Auxiliary cycle on eight vertices, with an extra output coordinate. -/
def aux : Diagram 8 8 where
  src := ![0,2,2,4,4,6,6,0]
  dst := ![1,1,3,3,5,5,7,7]
  apart := by decide
  simple := by decide

private def side (e : Fin 7) (x : Fin 8) := (x.val ≤ e.val) ↔ (e.val % 2 = 0)

/-- The path has one separating cut at each of its seven positions. -/
theorem pathForest : Forest path := by
  have a : ∀ e, side e (path.src e) := by unfold side;decide
  have b : ∀ e, ¬side e (path.dst e) := by unfold side;decide
  have d : ∀ e f, f ≠ e → (side e (path.src f) ↔ side e (path.dst f)) := by
    unfold side;decide
  exact fun e => ⟨side e,a e,b e,d e⟩

/-- All eight marked outputs on the doubled path have minimum eight. -/
theorem pathMinimum : IsLeast {r | (twice path).slices ∈ budget true 16 8 r} 8 :=
  ownMinimum path pathForest

/-- The split source, anchor and two-arrow pulse at the auxiliary sink. -/
def port : Port aux where
  split := 6
  anchor := 0
  sink := 7
  distinct := by decide
  split_src := by decide
  anchor_src := by decide
  terminal := by decide
  apart := by decide
  away := by decide
  pulse := ![0,0,0,0,0,0,0,-1]
  load := by
    simp [arrows,diff,aux,Fin.sum_univ_succ]

private theorem clip (i j : Fin 8) (x : ℂ) :
    diagonal (Port.mask 7 0) * single i j x * diagonal (Port.mask 6 0) =
      single i j (Port.mask 7 0 i * x * Port.mask 6 0 j) := by
  ext a b
  simp only [mul_diagonal,diagonal_mul,single_apply]
  split
  next h => obtain ⟨rfl,rfl⟩ := h; rfl
  simp

/-- Integrate the first five loads along the path and negate the sixth.
The seventh load is supplied separately by the pulse. -/
def potential (x : Fin 8 → ℂ) : Fin 8 → ℂ :=
  let a := x 1
  let b := x 2
  let c := x 3
  let d := x 4
  let e := x 5
  let f := x 6
  ![0,-a,b-a,b-a-c,b-a-c+d,b-a-c+d-e,b-a-c+d-e-f,b-a-c+d-e-f]

/-- Every represented slice, including the identity, is recovered in one
common limiting transport. -/
theorem recover (x : Fin 8 → ℂ) :
    port.curve (potential x) 0 + x 7 • single port.sink port.split 1 =
      arrows cycle (edges x) := by
  have h : diff aux (potential x) =
      ![x 1,x 2,x 3,x 4,x 5,-x 6,0,-potential x 7] := by
    funext i
    fin_cases i <;> simp [diff,aux,potential]
  rw [Port.curve,h,Port.shear]
  change diagonal (Port.mask 7 0) * (_ * (1 - single 6 0 1)) * diagonal (Port.mask 6 0) +
    x 7 • single 7 6 1 = _
  simp [arrows,aux,cycle,edges,Fin.sum_univ_succ,Matrix.mul_sub,Matrix.add_mul,
    Matrix.mul_add,Matrix.sub_mul,clip,Port.mask,Matrix.single_mul_single_of_ne]
  abel_nf
  simp [Matrix.single_neg,add_comm]

/-- Arbitrary output lists for this disconnected target share eight products. -/
theorem full {k : ℕ} (u : Fin k → Fin 8 → ℂ) :
    (fun l => (twice cycle).act (u l)) ∈ budget true 16 k 8 := by
  have e := port.coupled (fun l => u l 0) (fun l => u l 7) (fun l => potential (u l))
  simp only [add_assoc,recover] at e
  simp only [repeatAct]
  exact e

/-- Exact complex mixed border minimum, against all approximants. -/
theorem cycleMinimum : IsLeast {r | (twice cycle).slices ∈ budget true 16 8 r} 8 := by
  apply optimal cycle (fun i => Pi.single i 1) (full _) 1 1
    (b := Pi.single 0 1) (fun i => by simp [slice,RadicalAction.slices])
  rw [RadicalAction.normalized,det_one]
  exact isUnit_one

/-- No same-size forest fold explains this minimum. -/
theorem noFold {F : Diagram 8 7} (c : Fold F cycle) : ¬ Forest F := by
  have eq := c.active (by decide)
  subst F
  intro h
  obtain ⟨cut⟩ := h 0
  have a := cut.yes
  have b := cut.no
  have d := cut.same 1 (by decide)
  have e := cut.same 2 (by decide)
  have f := cut.same 3 (by decide)
  have g := cut.same 4 (by decide)
  have l := cut.same 5 (by decide)
  simp [cycle] at a b d e f g l
  exact b (d.mp (e.mpr (f.mp (g.mpr (l.mp a)))))

/-- Deleting 05 retains the vertices and the independent last edge. -/
def residual : Diagram 8 6 where
  src := ![0,2,2,4,4,6]
  dst := ![1,1,3,3,5,7]
  apart := by decide
  simple := by decide

private def part (e : Fin 6) (x : Fin 8) :=
  if e = 5 then x = 6 else (x.val ≤ e.val ↔ e.val % 2 = 0)

private theorem cutResidual : Forest residual := by
  have a : ∀ e, part e (residual.src e) := by unfold part;decide
  have b : ∀ e, ¬part e (residual.dst e) := by unfold part;decide
  have d : ∀ e f, f ≠ e → (part e (residual.src f) ↔ part e (residual.dst f)) := by
    unfold part;decide
  exact fun e => ⟨part e,a e,b e,d e⟩

/-- The deletion construction alone gives nine, one above the coupled cost. -/
theorem nine : (twice cycle).slices ∈ budget true 16 8 9 := by
  let x : Fin 8 → Fin 8 → ℂ := fun i => Pi.single i 1
  let y := fun i => ![x i 0,x i 1,x i 2,x i 3,x i 4,x i 5,x i 7]
  apply deletion cycle residual cutResidual x y (fun _ : Fin 1 => 0) (fun _ => 5)
    (fun i _ => x i 6) (fun _ => rfl)
  intro i
  simp [arrows,edges,y,residual,cycle,Fin.sum_univ_succ]
  abel

end Incidence.BilinearTensor.Branch.Matched
