module

public import CRT.Algebraic.Deformation.Lifting.BranchBudget

/-!
# Closing the forest construction under source identifications
Interpolate a projection with the identity and conjugate the entire list.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Branch
open Matrix Module RegularShear
variable {t m k : ℕ}

open Filter Topology
variable (F G : Diagram t m)

/-- A retraction of source labels preserving each sink and its singleton fibre. -/
structure Fold where
  φ : Fin t → Fin t
  idem : ∀ i, φ (φ i) = φ i
  sink : ∀ i e, φ i = F.dst e ↔ i = F.dst e
  dst : ∀ e, G.dst e = F.dst e
  src : ∀ e, G.src e = φ (F.src e)

namespace Fold
variable {F G} (c : Fold F G)

/-- Pull back vertex coordinates along the retraction. -/
def proj : Sq t := Matrix.of fun i j => if c.φ i = j then 1 else 0

/-- The limiting vertex map is idempotent. -/
theorem square : c.proj * c.proj = c.proj := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (c.φ i)]
  · simp [proj,c.idem]
  · intro b _ hb; simp [proj,Ne.symm hb]
  · simp

/-- All sink rows survive projection. -/
theorem left (x) : c.proj * arrows F x = arrows F x := by
  ext i j
  simp [Matrix.mul_apply,proj,ite_mul,arrows,single_apply,eq_comm (a := F.dst _),c.sink]

/-- Right multiplication identifies the specified source columns. -/
theorem right (x) : arrows F x * c.proj = arrows G x := by
  change (∑ e, Matrix.single (F.dst e) (F.src e) (x e)) * _ =
    ∑ e, Matrix.single (G.dst e) (G.src e) (x e)
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (F.src e)]
  · simp [single_apply,ite_and,proj,c.dst,c.src];split <;> simp_all
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- Identity on the range and scaling by z on the kernel. -/
def path (z : ℂ) := (1-z) • c.proj + z • (1 : Sq t)

/-- Invert the scaling away from zero. -/
theorem cancel (z : ℂ) (hz : z ≠ 0) : c.path z⁻¹ * c.path z = 1 := by
  simp only [path,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,smul_smul,c.square,mul_inv_cancel₀ hz,one_smul]
  rw [← add_assoc,← add_smul,← add_smul]
  rw [show (1-z)*(1-z⁻¹)+(1-z)*z⁻¹+z*(1-z⁻¹) = 0 by field_simp; ring,
    zero_smul,zero_add]

/-- An affine list extending conjugation across the singular parameter. -/
def curve (u : Fin k → Fin (m+1) → ℂ) (z : ℂ) (i : Fin k) :=
  dup (u i 0 • (1 : Sq t) + arrows F (edges (u i)) * c.path z)

/-- Away from zero all slices move by one conjugation. -/
theorem conjugate (u : Fin k → Fin (m+1) → ℂ) (z : ℂ) (hz : z ≠ 0) (i) :
    dup (c.path z⁻¹) * (twice F).act (u i) * dup (c.path z) = c.curve u z i := by
  rw [repeatAct,dup_mul,dup_mul]
  have h (x) : c.path z⁻¹ * arrows F x = arrows F x := by
    rw [path,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,c.left,Matrix.one_mul,
      ← add_smul,sub_add_cancel,one_smul]
  change dup (c.path z⁻¹ * (u i 0 • (1 : Sq t) + arrows F (edges (u i))) * _) = _
  rw [Matrix.mul_add,h,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,Matrix.smul_mul,c.cancel z hz]
  rfl

/-- Budget survives source identification, even for incompatible cyclic data. -/
theorem budgetOfFold (c : Fold F G) (forest : Forest F) (u : Fin k → Fin (m+1) → ℂ) :
    (fun i => (twice G).act (u i)) ∈ budget true (t+t) k t := by
  have hc : Continuous (c.curve u) := by unfold curve path; fun_prop
  have e : c.curve u 0 = fun i => (twice G).act (u i) := by
    funext i
    rw [repeatAct,RadicalAction.formula]
    simp [curve,path,c.right]
    rfl
  rw [← e]
  change c.curve u 0 ∈ closure (programs (t+t) k t)
  rw [← closure_closure]
  apply mem_closure_of_tendsto (hc.continuousWithinAt (s := {0}ᶜ) (x := 0))
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [← funext (c.conjugate u z hz)]
  exact transport_budget _ _ (limit := true) (T := fun i => (twice F).act (u i))
    (forestBudget F forest u)

/-- Regular transported lists from a folded forest attain the regular lower bound. -/
theorem minimumOfFold (c : Fold F G) (forest : Forest F) (u : Fin k → Fin (m+1) → ℂ)
    {T : Tensor (t+t) (t+t) k} {b : Fin k → ℂ}
    (P Q : Sq (t+t)) (e : ∀ i, slice T i = P * (twice G).act (u i) * Q)
    (hb : IsUnit (mixedContraction T b).det) :
    IsLeast {r | T ∈ budget true (t+t) k r} t :=
  optimal G u (c.budgetOfFold forest u) P Q e hb

end Fold

end Incidence.BilinearTensor.Branch
