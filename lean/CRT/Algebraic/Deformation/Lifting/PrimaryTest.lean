module

public import CRT.Algebraic.Deformation.Lifting.DoubleShear
public import CRT.Algebraic.Deformation.Lifting.TenMinors

/-!
# Transport and comparison for primary actions

The negative test permits arbitrary fixed expressions in a restricted
algebra, followed by two fixed matrix factors. The positive test compiles
lists of regular combinations and recombines invariant images at the
minimum. Neither transfer assumes that the input slices span their algebra.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor
open Matrix Module Filter Topology
variable {t k d n : ℕ} {T : Tensor (t+t) (t+t) k} {b : Fin k → ℂ}

/-- Every finite list in the embedded algebra of a minimal tuple inherits
its border budget, even before saturation or independence is tested. -/
theorem joint_budget (hb : IsUnit (mixedContraction T b).det)
    (h : T ∈ budget true (t+t) k t) (v : Fin d → Sq (t+t))
    (hv : ∀ i, v i ∈ joint (chart b T)) : v ∈ budget true (t+t) d t := by
  choose f hc he hm using fun i => joint_section _ _ (hv i)
  let F (Y : Fin k → Sq (t+t)) := fun i => f i Y
  have c : Continuous F := continuous_pi hc
  have eq : F (chart b T) = v := funext he
  change v ∈ closure (programs (t+t) d t)
  rw [← eq]
  apply closure_mono _ (c.continuousWithinAt.mem_closure_image (border_chart T b hb h))
  rintro _ ⟨Y,⟨p⟩,rfl⟩
  choose w hw using fun i => p.covers _ (hm i Y)
  exact (paired_slices _).mpr ⟨p.U,p.V,w,fun i => (hw i).symm⟩

/-- Test a list manufactured inside a corner, then transported by fixed
rectangular matrices. Only the resulting list must be independent. -/
theorem corner_test {s : ℕ} (hb : IsUnit (mixedContraction T b).det)
    (h : T ∈ budget true (t+t) k t) {E : Sq (t+t)}
    (hm : E ∈ joint (chart b T)) (he : E * E = E) (B : Block E (s+s))
    (v : Fin s → Sq (s+s)) (hv : ∀ i, v i ∈ joint (B.restrict (chart b T)))
    (P : Matrix (Fin n) (Fin (s+s)) ℂ) (Q : Matrix (Fin (s+s)) (Fin n) ℂ)
    (hi : LinearIndependent ℂ (fun i => P * v i * Q)) (q : ℕ) :
    s ≤ Graded.H (fun i => P * v i * Q) q := by
  have hu := chart_unit T b hb
  have hl := local_minimum (restrict_budget hb h E hm he) B b hu
  have e := B.unit _ _ hu
  have eq : chart b (B.restrict (chart b T)) = B.restrict (chart b T) := by
    funext i
    change (mixedContraction (B.restrict (chart b T)) b)⁻¹ * B.restrict (chart b T) i = _
    rw [e,inv_one,Matrix.one_mul]
  have z := joint_budget (T := B.restrict (chart b T)) (b := b)
    (by rw [e]; simp) hl.1 v (by rw [eq]; exact hv)
  exact Graded.border hi (transport_budget P Q z) q

/-- Any generated ten-dimensional image exposing this pencil obstructs
minimal global approximation, including after a fixed basis change. -/
theorem Ten.corner_excluded (hb : IsUnit (mixedContraction T b).det)
    {E : Sq (t+t)} (hm : E ∈ joint (chart b T)) (he : E * E = E)
    (B : Block E 10) (v : Fin 5 → Sq 10)
    (hv : ∀ i, v i ∈ joint (B.restrict (chart b T)))
    (P Q : Sq 10) (eq : ∀ i, P * v i * Q = bad.slices i) :
    T ∉ budget true (t+t) k t := by
  intro h
  have e : (fun i => P * v i * Q) = bad.slices := funext eq
  have r := corner_test (s := 5) hb h hm he B v hv P Q
    (by rw [e]; exact bad.independent faithful) 7
  rw [e,hilbert 7 le_rfl] at r
  omega

namespace RegularShear

/-- Any fixed output combinations with a regular direction attain the
rank minimum, even with fixed left and right input factors. -/
theorem minimum (o : Fin t) (u : Fin k → Fin t → ℂ) (P Q : Sq (t+t))
    (e : ∀ i, slice T i = P * (good o).act (u i) * Q)
    (hb : IsUnit (mixedContraction T b).det) :
    IsLeast {r | T ∈ budget true (t+t) k r} t := by
  refine ⟨?_,fun _ h => regular_budget_lower T b hb (budget.border (limit := true) h)⟩
  have h := transport_budget P Q (limit := true) (T := fun i => (good o).act (u i))
    (t := t) (approximate o u)
  change (fun i => P * (good o).act (u i) * Q) ∈ budget true (t+t) k t at h
  rw [← funext e] at h
  exact h

/-- Recombine square-zero regular images. Zero images need no chosen unit. -/
theorem blocks {ι : Type} [Fintype ι] (hb : IsUnit (mixedContraction T b).det)
    (E : ι → Sq (t+t)) (hm : ∀ i, E i ∈ joint (chart b T))
    (he : ∀ i, E i * E i = E i) (hs : ∑ i, E i = 1)
    (hc : ∀ i j, chart b T j * E i = E i * chart b T j)
    (modelled : ∀ i, (E i).rank = 0 ∨
      ∃ (s : ℕ) (B : Block (E i) (s+s)) (o : Fin s) (u : Fin k → Fin s → ℂ)
        (P Q : Sq (s+s)), ∀ j, B.restrict (chart b T) j = P * (good o).act (u j) * Q) :
    IsLeast {r | T ∈ budget true (t+t) k r} t := by
  refine ⟨(budget_iff_blocks (limit := true) hb E hm he hs hc).mpr ?_,
    fun _ h => regular_budget_lower T b hb (budget.border (limit := true) h)⟩
  intro i
  rcases modelled i with z|⟨s,B,o,u,P,Q,e⟩
  · refine ⟨0,z,fun B => ?_⟩
    apply subset_closure
    apply (paired_slices _).mpr
    exact ⟨0,0,0,fun _ => Matrix.ext fun i _ => Fin.elim0 i⟩
  · apply local_of_one_block B
    exact (minimum (T := B.restrict (chart b T)) (b := b) o u P Q e
      (by rw [B.unit _ _ (chart_unit T b hb)]; simp)).1

end RegularShear

namespace Ten
open RegularShear

/-- Concrete algebra equivalence for the two five-coordinate actions. -/
def sameAlgebra : joint bad.slices ≃ₐ[ℂ] joint (good (0 : Fin 5)).slices :=
  bad.compare _ faithful (RegularShear.faithful _)

/-- Matched trace and characteristic polynomial for every combination. -/
theorem matched (u : Fin 5 → ℂ) :
    (bad.act u).trace = ((good (0 : Fin 5)).act u).trace ∧
    (bad.act u).charpoly = ((good (0 : Fin 5)).act u).charpoly :=
  ⟨(bad.character u).1.trans (((good (0 : Fin 5)).character u).1.symm),
   (bad.character u).2.trans (((good (0 : Fin 5)).character u).2.symm)⟩

/-- Equal abstract data, different answers at the minimum mixed budget. -/
theorem contrast :
    IsLeast {r | (good (0 : Fin 5)).slices ∈ budget true 10 5 r} 5 ∧
    ∀ r, bad.slices ∈ budget true 10 5 r → 6 ≤ r := by
  refine ⟨?_,fun _ h => lower h⟩
  exact minimum (T := (good (0 : Fin 5)).slices) (b := Pi.single 0 1) 0
    (fun i => Pi.single i 1) 1 1 (fun i => by rw [Matrix.one_mul,Matrix.mul_one]; rfl)
    (by rw [RadicalAction.normalized]; simp)

end Ten
end Incidence.BilinearTensor
