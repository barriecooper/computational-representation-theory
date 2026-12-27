module

public import CRT.Algebraic.Deformation.Lifting.PrimaryTest

/-!
# Simple bipartite primary actions
Use Diagram with arbitrary vertex and edge counts. The scalar has label zero,
edge e has label e.succ. Matrices act on columns. The repeated representation
uses the same coordinates in both blocks.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Branch
open Matrix Module RegularShear
variable {t m k : ℕ}

/-- A labelled simple bipartite diagram. Vertices not used by either endpoint
are allowed. All arrows point from the source part to the sink part. -/
structure Diagram (t m : ℕ) where
  /-- Source of each arrow. -/
  src : Fin m → Fin t
  /-- Sink of each arrow. -/
  dst : Fin m → Fin t
  /-- The two parts are disjoint. -/
  apart : ∀ e f, src e ≠ dst f
  /-- Parallel arrows are excluded. -/
  simple : ∀ e f, dst e = dst f → src e = src f → e = f

variable (G : Diagram t m)

/-- Independently weighted matrix units. -/
def arrows : (Fin m → ℂ) →ₗ[ℂ] Sq t where
  toFun x := ∑ e, Matrix.single (G.dst e) (G.src e) (x e)
  map_add' x y := by
    ext i j
    simp [Matrix.sum_apply,single_apply,ite_add_zero,Finset.sum_add_distrib]
  map_smul' c x := by
    ext i j
    simp [Matrix.sum_apply,single_apply,Finset.mul_sum,mul_ite]

/-- A labelled entry reads exactly one edge coordinate. -/
theorem readEdge (x : Fin m → ℂ) (e : Fin m) :
    arrows G x (G.dst e) (G.src e) = x e := by
  simp only [arrows,LinearMap.coe_mk,AddHom.coe_mk,Matrix.sum_apply,single_apply]
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ ne
    exact ite_eq_right fun h => ne (G.simple _ _ h.1 h.2)
  simp

/-- Every nonzero entry belongs to the active support. -/
theorem locate {x : Fin m → ℂ} {i j} (h : arrows G x i j ≠ 0) :
    ∃ e, G.dst e = i ∧ G.src e = j ∧ x e ≠ 0 := by
  by_contra q
  apply h
  simp only [arrows,LinearMap.coe_mk,AddHom.coe_mk,Matrix.sum_apply,single_apply]
  apply Finset.sum_eq_zero
  intro e _
  split
  next b => exact Classical.byContradiction fun w => q ⟨e,b.1,b.2,w⟩
  rfl

/-- Every unit is an actual radical slice. -/
theorem arrowUnit (e : Fin m) :
    arrows G (Pi.single e 1) = Matrix.single (G.dst e) (G.src e) 1 := by
  simp only [arrows,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ ne; simp [ne]
  simp

/-- There are no composable arrows, even with different weights. -/
theorem annihilate (x y) : arrows G x * arrows G y = 0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases h : arrows G x i l = 0
  · rw [h,zero_mul]
  obtain ⟨e,_,rfl,_⟩ := locate G h
  by_cases w : arrows G y (G.src e) j = 0
  · rw [w,mul_zero]
  obtain ⟨f,q,_,_⟩ := locate G w
  exact (G.apart e f q.symm).elim

/-- Unpack the edge coordinates after the scalar. -/
def edges (x : Fin (m+1) → ℂ) (e : Fin m) := x e.succ

/-- The single undoubled module. -/
def rep : RadicalAction (m+1) t 0 where
  N := (arrows G).comp (LinearMap.pi fun e : Fin m =>
    (LinearMap.proj e.succ : (Fin (m+1) → ℂ) →ₗ[ℂ] ℂ))
  unit := by
    change arrows G (edges (Pi.single 0 1)) = 0
    rw [show edges (m := m) (Pi.single 0 1) = 0 by ext e;simp [edges],map_zero]
  zero _ _ := annihilate G _ _

/-- Two identical copies of the same action. -/
def twice : RadicalAction (m+1) (t+t) 0 where
  N := dup.comp (rep G).N
  unit := by simp [(rep G).unit]
  zero u v := by simp [dup_mul,(rep G).zero]

/-- Doubling also repeats the scalar. -/
theorem repeatAct (x) : (twice G).act x = dup ((rep G).act x) := by
  simp [RadicalAction.formula,twice,dup_one]

/-- The action is faithful on nonempty vertex sets. -/
theorem faithfulSingle (ht : 0 < t) : Function.Injective (rep G).act := by
  intro x y h
  have d (u : Fin (m+1) → ℂ) (i : Fin t) : (rep G).act u i i = u 0 := by
    have e : arrows G (edges u) i i = 0 := by
      by_contra w
      obtain ⟨a,l,r,_⟩ := locate G w
      exact G.apart a a (r.trans l.symm)
    change (u 0 • (1 : Sq t) + arrows G (edges u)) i i = _
    simp [e]
  funext i
  cases i using Fin.cases with
  | zero => exact (d x ⟨0,ht⟩).symm.trans ((congrArg (fun A : Sq t => A ⟨0,ht⟩ ⟨0,ht⟩) h).trans
      (d y ⟨0,ht⟩))
  | succ e =>
    have w := congrArg (fun A : Sq t => A (G.dst e) (G.src e)) h
    change (x 0 • (1 : Sq t) + arrows G (edges x)) (G.dst e) (G.src e) =
      (y 0 • (1 : Sq t) + arrows G (edges y)) (G.dst e) (G.src e) at w
    simpa [Matrix.one_apply,(G.apart e e).symm,readEdge,edges] using w

/-- The embedded doubled algebra has dimension one plus the number of edges. -/
theorem dimension (ht : 0 < t) : finrank ℂ (joint (twice G).slices) = m+1 := by
  apply (twice G).dimension
  intro x y e
  rw [repeatAct,repeatAct] at e
  exact faithfulSingle G ht (dup_injective e)

end Incidence.BilinearTensor.Branch
