module

public import CRT.Algebraic.Affine.GraphDeformation
public import CRT.Algebraic.Deformation.Lifting.SchurEnergy
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

namespace Incidence.AffineGraph

open Linearized
open scoped RealInnerProductSpace

noncomputable section

abbrev PathBoundary := WithLp 2 (ℝ × ℝ)

def boundaryBlock (a b : ℝ) : PathBoundary →ₗ[ℝ] PathBoundary :=
  (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toLinearMap.comp
    (((a • LinearMap.fst ℝ ℝ ℝ).prod (b • LinearMap.snd ℝ ℝ ℝ)).comp
      (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).toLinearMap)

def crossBlock (a b : ℝ) : ℝ →ₗ[ℝ] PathBoundary :=
  (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toLinearMap.comp
    ((-a • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).prod (-b • LinearMap.id))

def internalBlock (a b : ℝ) : ℝ →ₗ[ℝ] ℝ := (a+b) • LinearMap.id

theorem cross_adjoint (a b : ℝ) (p : PathBoundary) :
    LinearMap.adjoint (crossBlock a b) p = -a*p.fst-b*p.snd := by
  have h := LinearMap.adjoint_inner_right (crossBlock a b) (1 : ℝ) p
  rw [WithLp.prod_inner_apply] at h
  change ⟪(1:ℝ),LinearMap.adjoint (crossBlock a b) p⟫ =
    ⟪-a*1,p.fst⟫ + ⟪-b*1,p.snd⟫ at h
  simp only [RCLike.inner_apply, RCLike.conj_to_real, mul_one] at h
  linarith

theorem path_block_forces (a b x y z : ℝ) :
    let p : PathBoundary := WithLp.toLp 2 (x,z)
    let f := boundaryBlock a b p + crossBlock a b y
    twoEdgePath.laplacian (fun _ => 1) (fun i => if i then b else a) (pathState x y z) =
      pathState f.fst (LinearMap.adjoint (crossBlock a b) p + internalBlock a b y) f.snd := by
  intro p f
  rw [cross_adjoint]
  change twoEdgePath.laplacian (fun _ => 1) (fun i => if i then b else a) (pathState x y z) =
    pathState (a*x + -a*y) (-a*x-b*z+(a+b)*y) (b*z + -b*y)
  funext i
  fin_cases i <;>
    simp [Graph.laplacian, Graph.incidenceAdjoint, Graph.deltaOver, twoEdgePath, pathState] <;> ring

theorem path_block_energy (a b x y z : ℝ) :
    Schur.energy (boundaryBlock a b) (crossBlock a b) (internalBlock a b)
      (WithLp.toLp 2 (x,z)) y =
      twoEdgePath.energy (fun i => if i then b else a) (pathState x y z) := by
  rw [path_energy, Schur.energy, WithLp.prod_inner_apply, cross_adjoint]
  change ⟪x,a*x + -a*y⟫ + ⟪z,b*z + -b*y⟫ +
    ⟪y,-a*x-b*z+(a+b)*y⟫ = _
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  ring

theorem path_attained_force (a b x z : ℝ) (h : 0 < a+b) (f : PathBoundary) :
    (Schur.system (boundaryBlock a b) (crossBlock a b) (internalBlock a b)).Attains
      (WithLp.toLp 2 (x,z)) f ↔
      f.fst = (a*b/(a+b))*(x-z) ∧ f.snd = (a*b/(a+b))*(z-x) := by
  let p : PathBoundary := WithLp.toLp 2 (x,z)
  have hi (v : ℝ) (hv : v ≠ 0) : 0 < ⟪v,internalBlock a b v⟫ := by
    change ⟪v,(a+b)*v⟫ > 0
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    exact mul_pos h (sq_pos_of_ne_zero hv) |>.trans_eq (by ring)
  let C := Schur.internalEquiv (internalBlock a b) hi
  have hy := Schur.extension_equation (crossBlock a b) C p
  rw [cross_adjoint] at hy
  change (a+b)*Schur.extension (crossBlock a b) C p = -(-a*x-b*z) at hy
  have hu : Schur.extension (crossBlock a b) C p = (a*x+b*z)/(a+b) := by
    apply (eq_div_iff h.ne').mpr
    linarith only [hy]
  change (Schur.system (boundaryBlock a b) (crossBlock a b) C.toLinearMap).Attains p f ↔ _
  rw [Schur.attains_iff]
  have h₀ : (Schur.effective (boundaryBlock a b) (crossBlock a b) C p).fst =
      (a*b/(a+b))*(x-z) := by
    change a*x + -a*Schur.extension (crossBlock a b) C p = _
    rw [hu]
    field_simp [h.ne']
    ring
  have h₁ : (Schur.effective (boundaryBlock a b) (crossBlock a b) C p).snd =
      (a*b/(a+b))*(z-x) := by
    change b*z + -b*Schur.extension (crossBlock a b) C p = _
    rw [hu]
    field_simp [h.ne']
    ring
  rw [← h₀, ← h₁]
  exact ⟨fun he => he ▸ ⟨rfl,rfl⟩,
    fun he => (WithLp.equiv 2 (ℝ × ℝ)).injective (Prod.ext he.1 he.2)⟩

end

end Incidence.AffineGraph
