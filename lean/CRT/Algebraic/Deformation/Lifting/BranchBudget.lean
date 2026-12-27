module

public import CRT.Algebraic.Deformation.Lifting.BranchShear

/-!
# From potentials to minimum mixed border cost
The same paired frames compile all outputs. Only the affine tuples converge.
Use minimum for compatible lists and forestMinimum when every edge is free.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Branch
open Matrix Module RegularShear
variable {t m k : ℕ}

open Filter Topology
variable (G : Diagram t m)

/-- Affine deformation of a doubled list, with one primitive per output. -/
def perturb (u : Fin k → Fin (m+1) → ℂ) (p : Fin k → Fin t → ℂ) (z : ℂ) (i : Fin k) :=
  (twice G).act (u i) + z • dup (diagonal (p i))

/-- Both copies use the same ordered weights and one common eigenbasis. -/
def frames (u : Fin k → Fin (m+1) → ℂ) (p : Fin k → Fin t → ℂ)
    (hp : ∀ i, diff G (p i) = edges (u i)) (z : ℂ) (hz : z ≠ 0) :
    PairedChart (perturb G u p z) t where
  U := (twins (move G z⁻¹)).submatrix finSumFinEquiv.symm id
  V := (twins (move G (-z⁻¹))).submatrix id finSumFinEquiv.symm
  uv := by
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id,twins_mul,undo]
    exact dup_one
  vu := by
    rw [submatrix_mul_equiv,twins_mul,show move G (-z⁻¹)*move G z⁻¹ = 1 by
      simpa using undo G (-z⁻¹),submatrix_id_id]
    exact fromBlocks_one
  weights i := spectrum z (u i 0) (p i)
  eqn i := by
    rw [perturb,repeatAct,← map_smul,← map_add]
    have e := diagonalForm G z hz (u i 0) (p i)
    rw [hp] at e
    change dup (u i 0 • (1 : Sq t) + arrows G (edges (u i)) + z • diagonal (p i)) = _
    rw [← e]
    have h (w : Fin t → ℂ) : diagonal (repeated w) = twins (diagonal w) :=
      (fromBlocks_diagonal w w).symm
    simp only [model,LinearMap.coe_mk,AddHom.coe_mk,h,dup,← twins_mul]
    rw [submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id]

/-- Every compatible list is a limit of actual t-product mixed programs.
This includes cyclic graphs when the selected coordinates satisfy the relations. -/
theorem compatible (u : Fin k → Fin (m+1) → ℂ)
    (h : ∀ i, Balanced G (edges (u i))) :
    (fun i => (twice G).act (u i)) ∈ budget true (t+t) k t := by
  choose p hp using fun i => (balancedIff G _).mp (h i)
  have hc : Continuous (perturb G u p) := by unfold perturb;fun_prop
  have e : perturb G u p 0 = fun i => (twice G).act (u i) := by funext i;simp [perturb]
  rw [← e]
  change perturb G u p 0 ∈ closure (programs (t+t) k t)
  apply mem_closure_of_tendsto (hc.continuousWithinAt (s := {0}ᶜ) (x := 0))
  filter_upwards [self_mem_nhdsWithin] with z hz
  let q := frames G u p hp z hz
  exact (paired_slices _).mpr ⟨q.U,q.V,q.weights,q.eqn⟩

/-- Unrestricted lists on forests. There is no span or independence requirement. -/
theorem forestBudget (forest : Forest G) (u : Fin k → Fin (m+1) → ℂ) :
    (fun i => (twice G).act (u i)) ∈ budget true (t+t) k t :=
  compatible G u (fun _i => (balancedIff G _).mpr ⟨_,primitive G forest _⟩)

variable {T : Tensor (t+t) (t+t) k} {b : Fin k → ℂ}

/-- Transport the upper witness through fixed input factors and use the
regular combination of the transported slices for the opposite inequality. -/
theorem optimal (u : Fin k → Fin (m+1) → ℂ)
    (h : (fun i => (twice G).act (u i)) ∈ budget true (t+t) k t)
    (P Q : Sq (t+t)) (e : ∀ i, slice T i = P * (twice G).act (u i) * Q)
    (hb : IsUnit (mixedContraction T b).det) :
    IsLeast {r | T ∈ budget true (t+t) k r} t := by
  refine ⟨?_,fun _ a => regular_budget_lower T b hb (budget.border (limit := true) a)⟩
  have a := transport_budget P Q (limit := true) (T := fun i => (twice G).act (u i))
    (t := t) h
  change (fun i => P * (twice G).act (u i) * Q) ∈ budget true (t+t) k t at a
  rw [← funext e] at a
  exact a

/-- A regular compatible list has minimum cost after the specified transport. -/
theorem minimum (u : Fin k → Fin (m+1) → ℂ) (h : ∀ i, Balanced G (edges (u i)))
    (P Q : Sq (t+t)) (e : ∀ i, slice T i = P * (twice G).act (u i) * Q)
    (hb : IsUnit (mixedContraction T b).det) :
    IsLeast {r | T ∈ budget true (t+t) k r} t :=
  optimal G u (compatible G u h) P Q e hb

/-- Minimum for every regular list modelled by a doubled forest. -/
theorem forestMinimum (forest : Forest G) (u : Fin k → Fin (m+1) → ℂ)
    (P Q : Sq (t+t)) (e : ∀ i, slice T i = P * (twice G).act (u i) * Q)
    (hb : IsUnit (mixedContraction T b).det) :
    IsLeast {r | T ∈ budget true (t+t) k r} t :=
  optimal G u (forestBudget G forest u) P Q e hb

/-- The complete marked presentation always has a regular unit. -/
theorem ownMinimum (forest : Forest G) :
    IsLeast {r | (twice G).slices ∈ budget true (t+t) (m+1) r} t := by
  apply forestMinimum G forest (fun i => Pi.single i 1) 1 1
    (b := Pi.single 0 1) (fun i => by simp [slice,RadicalAction.slices])
  rw [RadicalAction.normalized,det_one]
  exact isUnit_one

end Incidence.BilinearTensor.Branch
