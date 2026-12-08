module

public import CRT.Algebraic.Affine.Jacobian
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

@[expose] public section

namespace Incidence.AffineGraph.Degeneration

open MvPolynomial Matrix

/-- Two ordered copies of the same edge, with both endpoint vertices shared. -/
def parallel : Graph Bool Bool := ⟨fun _ => false, fun _ => true⟩

variable {K : Type*}

noncomputable def scaledRows [CommRing K] (t : K) (b : Bool → K) (e : Bool) :
    MvPolynomial Bool K :=
  C t * parallel.residual b e

@[simp] theorem eval_scaledRows [CommRing K] (t : K) (b x : Bool → K) (e : Bool) :
    eval x (scaledRows t b e) = t * (x true - x false - b e) := by
  simp [scaledRows, parallel]

/-- Both constraints scale, so the rank of the actual differential can drop. -/
noncomputable def family [CommRing K] (e : Bool) :
    MvPolynomial Bool (Polynomial K) :=
  scaledRows Polynomial.X 0 e

theorem family_specializes [CommRing K] (t : K) (e : Bool) :
    map (Polynomial.evalRingHom t) (family e) = scaledRows t 0 e := by
  simp [family, scaledRows, Graph.residual, Polynomial.coe_evalRingHom]

theorem family_has_base [CommRing K] (e : Bool) :
    eval (0 : Bool → Polynomial K) (family e) = 0 := by
  simp only [family, eval_scaledRows, Pi.zero_apply, sub_zero, mul_zero]

noncomputable def differential [CommRing K] (t : K) : (Bool → K) →ₗ[K] Bool → K :=
  (Specialization.evaluatedJacobian id (scaledRows t 0) 0).mulVecLin

theorem specialize_family_jacobian [CommRing K] (t : K) :
    Specialization.evaluatedJacobian id (scaledRows t 0) 0 =
      (Specialization.evaluatedJacobian id (family : Bool → MvPolynomial Bool (Polynomial K))
        (0 : Bool → Polynomial K)).map (Polynomial.evalRingHom t) := by
  have hp : (fun e => map (Polynomial.evalRingHom t) (family e)) = scaledRows t 0 :=
    funext (family_specializes t)
  have hz : (Polynomial.evalRingHom t) ∘ (0 : Bool → Polynomial K) = 0 := by
    funext i
    exact map_zero _
  simpa only [hp, hz] using
    (Specialization.specialize_jacobian (id : Bool → Bool) (Polynomial.evalRingHom t)
      (0 : Bool → Polynomial K) family)

theorem differential_apply [CommRing K] (t : K) (u : Bool → K) (e : Bool) :
    differential t u e = t * (u true - u false) := by
  change (Specialization.evaluatedJacobian id (scaledRows t 0) 0 *ᵥ u) e = _
  simp [Matrix.mulVec, dotProduct, Specialization.evaluatedJacobian, scaledRows,
    Graph.residual, parallel, pderiv_X, Pi.single_apply, mul_add, add_comm, sub_eq_add_neg]

@[simp] theorem differential_zero [CommRing K] : differential (0 : K) = 0 := by
  apply LinearMap.ext
  intro u
  funext e
  simp [differential_apply]

def difference [CommRing K] : (Bool → K) →ₗ[K] K where
  toFun y := y true - y false
  map_add' x y := by
    change (x true + y true) - (x false + y false) = (x true - x false) + (y true - y false)
    abel
  map_smul' r y := by
    change r * y true - r * y false = r * (y true - y false)
    rw [mul_sub]

theorem difference_surjective [CommRing K] : Function.Surjective (difference (K := K)) := by
  intro y
  exact ⟨fun e => if e then y else 0, sub_zero _⟩

theorem kernel_nonzero [Field K] {t : K} (ht : t ≠ 0) (u : Bool → K) :
    u ∈ LinearMap.ker (differential t) ↔ u true = u false := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have he : differential t u true = 0 := congrFun h true
    rw [differential_apply, mul_eq_zero] at he
    exact sub_eq_zero.mp (he.resolve_left ht)
  · intro h
    funext e
    simp [differential_apply, h]

theorem range_nonzero [Field K] {t : K} (ht : t ≠ 0) :
    LinearMap.range (differential t) = LinearMap.ker (difference (K := K)) := by
  ext y
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨u, rfl⟩
    change differential t u true - differential t u false = 0
    rw [differential_apply, differential_apply, sub_self]
  · intro h
    change y true - y false = 0 at h
    refine ⟨fun v => if v then t⁻¹ * y false else 0, ?_⟩
    funext e
    rw [differential_apply]
    simp only [ite_true, Bool.false_eq_true, ite_false, sub_zero, ← mul_assoc,
      mul_inv_cancel₀ ht, one_mul]
    cases e with
    | false => rfl
    | true => exact (sub_eq_zero.mp h).symm

noncomputable def kernelNonzero [Field K] {t : K} (ht : t ≠ 0) :
    LinearMap.ker (differential t) ≃ₗ[K] K where
  toFun u := u.val false
  invFun a := ⟨fun _ => a, (kernel_nonzero ht _).mpr rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := by
    apply Subtype.ext
    funext e
    cases e with
    | false => rfl
    | true => exact ((kernel_nonzero ht u.val).mp u.property).symm
  right_inv _ := rfl

noncomputable def cokernelNonzero [Field K] {t : K} (ht : t ≠ 0) :
    ((Bool → K) ⧸ LinearMap.range (differential t)) ≃ₗ[K] K :=
  (Submodule.quotEquivOfEq _ _ (range_nonzero ht)).trans
    ((difference (K := K)).quotKerEquivOfSurjective (difference_surjective (K := K)))

noncomputable def kernelZero [Field K] :
    LinearMap.ker (differential (0 : K)) ≃ₗ[K] (Bool → K) := by
  rw [differential_zero, LinearMap.ker_zero]
  exact Submodule.topEquiv

noncomputable def cokernelZero [Field K] :
    ((Bool → K) ⧸ LinearMap.range (differential (0 : K))) ≃ₗ[K] (Bool → K) :=
  (LinearMap.range (differential (0 : K))).quotEquivOfEqBot (by rw [differential_zero, LinearMap.range_zero])

theorem rank_nonzero [Field K] {t : K} (ht : t ≠ 0) :
    Module.finrank K (LinearMap.range (differential t)) = 1 := by
  have h := (differential t).finrank_range_add_finrank_ker
  rw [(kernelNonzero ht).finrank_eq, Module.finrank_self, Module.finrank_pi_fintype] at h
  simpa using h

theorem rank_zero [Field K] :
    Module.finrank K (LinearMap.range (differential (0 : K))) = 0 := by
  rw [differential_zero, LinearMap.range_zero]
  exact finrank_bot _ _

theorem fiber_dimensions_nonzero [Field K] {t : K} (ht : t ≠ 0) :
    Module.finrank K (LinearMap.ker (differential t)) = 1 ∧
      Module.finrank K ((Bool → K) ⧸ LinearMap.range (differential t)) = 1 := by
  rw [(kernelNonzero ht).finrank_eq, (cokernelNonzero ht).finrank_eq, Module.finrank_self]
  exact ⟨rfl, rfl⟩

theorem fiber_dimensions_zero [Field K] :
    Module.finrank K (LinearMap.ker (differential (0 : K))) = 2 ∧
      Module.finrank K ((Bool → K) ⧸ LinearMap.range (differential (0 : K))) = 2 := by
  rw [(kernelZero (K := K)).finrank_eq, (cokernelZero (K := K)).finrank_eq,
    Module.finrank_pi_fintype]
  simp

/-- The nonconstant vertex correction is special to the zero fiber. -/
theorem special_vertex_direction [Field K] {t : K} (ht : t ≠ 0) :
    (fun v : Bool => if v then (1 : K) else 0) ∈ LinearMap.ker (differential 0) ∧
      (fun v : Bool => if v then (1 : K) else 0) ∉ LinearMap.ker (differential t) := by
  simp [differential_zero, kernel_nonzero ht]

/-- The common edge direction is a boundary away from zero and survives at zero. -/
theorem special_edge_class [Field K] {t : K} (ht : t ≠ 0) :
    (Submodule.Quotient.mk (fun _ : Bool => (1 : K)) :
      (Bool → K) ⧸ LinearMap.range (differential t)) = 0 ∧
    (Submodule.Quotient.mk (fun _ : Bool => (1 : K)) :
      (Bool → K) ⧸ LinearMap.range (differential (0 : K))) ≠ 0 := by
  constructor
  · rw [Submodule.Quotient.mk_eq_zero, range_nonzero ht, LinearMap.mem_ker]
    exact sub_self _
  · intro h
    rw [Submodule.Quotient.mk_eq_zero, differential_zero, LinearMap.range_zero, Submodule.mem_bot] at h
    exact one_ne_zero (congrFun h false)

/-- Inconsistent prescribed labels become invisible when both rows vanish. -/
theorem scaled_constraints_iff [Field K] (t : K) (b : Bool → K) :
    (∃ x : Bool → K, ∀ e, eval x (scaledRows t b e) = 0) ↔
      t = 0 ∨ b false = b true := by
  constructor
  · rintro ⟨x, hx⟩
    by_cases ht : t = 0
    · exact Or.inl ht
    · right
      have h e := (mul_eq_zero.mp ((eval_scaledRows t b x e).symm.trans (hx e))).resolve_left ht
      exact (sub_eq_zero.mp (h false)).symm.trans (sub_eq_zero.mp (h true))
  · rintro (rfl | h)
    · exact ⟨0, fun _ => by simp only [eval_scaledRows, zero_mul]⟩
    · refine ⟨fun v => if v then b false else 0, fun e => ?_⟩
      cases e <;> simp [h]

/-- Unit scaling gives the existing row-change contraction of the based matrices. -/
noncomputable def nonzeroRowChange [Field K] {t : K} (ht : t ≠ 0) :
    PresentationContraction.Contraction
      (Specialization.evaluatedJacobian id (scaledRows t 0) 0)
      (Specialization.evaluatedJacobian id (scaledRows (1 : K) 0) 0) := by
  let J := Specialization.evaluatedJacobian id (scaledRows (1 : K) 0) 0
  let U := t • (1 : Matrix Bool Bool K)
  let V := t⁻¹ • (1 : Matrix Bool Bool K)
  have hJ : Specialization.evaluatedJacobian id (scaledRows t 0) 0 = U * J := by
    rw [show U * J = t • J by simp [U]]
    ext e v
    simp [J, Specialization.evaluatedJacobian, scaledRows]
  rw [hJ]
  exact PresentationContraction.Contraction.rowChange J U V
    (by simp [U, V, smul_smul, mul_inv_cancel₀ ht])
    (by simp [U, V, smul_smul, inv_mul_cancel₀ ht])

/-- The common edge direction in the base-ring cokernel is nonzero and killed by the parameter. -/
theorem parameter_torsion [Field K] :
    let p := LinearMap.range (differential (Polynomial.X : Polynomial K))
    let q := p.mkQ (fun _ : Bool => (1 : Polynomial K))
    q ≠ 0 ∧ (Polynomial.X : Polynomial K) • q = 0 := by
  dsimp only
  constructor
  · intro h
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨u, hu⟩ := h
    have he : (Polynomial.X : Polynomial K) * (u true - u false) = 1 :=
      (differential_apply _ _ false).symm.trans (congrFun hu false)
    have hz := congrArg (Polynomial.eval (0 : K)) he
    simp at hz
  · rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨fun v => if v then 1 else 0, ?_⟩
    funext e
    rw [differential_apply]
    change Polynomial.X * ((1 : Polynomial K) - 0) = Polynomial.X * 1
    rw [sub_zero]

#print axioms specialize_family_jacobian
#print axioms rank_nonzero
#print axioms rank_zero
#print axioms fiber_dimensions_nonzero
#print axioms fiber_dimensions_zero
#print axioms special_edge_class
#print axioms scaled_constraints_iff
#print axioms nonzeroRowChange
#print axioms parameter_torsion

end Incidence.AffineGraph.Degeneration
