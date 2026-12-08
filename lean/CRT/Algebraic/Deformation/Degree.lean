module

public import CRT.Algebraic.Deformation.Tangent
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms

theorem formVariation_degree_le {b : ℕ} (f df : AffineForm r t)
    (v dv : Fin t → Polynomials r) (hb : 1 ≤ b)
    (hv : ∀ j, (v j).totalDegree ≤ b) (hdv : ∀ j, (dv j).totalDegree ≤ b) :
    (formVariation f df v dv).totalDegree ≤ b := by
  unfold formVariation
  apply (totalDegree_add _ _).trans (max_le (df.degree_le v hb hv) ?_)
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_smul_le _ _).trans
  refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (fun j => ?_)) i
  · simp [tangentBasis]
  · simp [tangentBasis]
  · simpa [tangentBasis] using hdv j

theorem registerDerivative_degree_le (p : Program r t) (d : StageForms r t ℂ) (i : Fin t) :
    (registerDerivative p d i).totalDegree ≤ 2 ^ t := by
  induction p with
  | empty => exact i.elim0
  | @push n p l h ih =>
    rw [registerDerivative_push]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero, pow_succ, Nat.mul_two]
      have hb : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
      have hv := p.register_degree_le
      have hl := formVariation_degree_le l (d (Fin.last n)).1 _ _ hb hv (ih d.prefix)
      have hh := formVariation_degree_le h (d (Fin.last n)).2 _ _ hb hv (ih d.prefix)
      exact (totalDegree_add _ _).trans (max_le
        ((totalDegree_mul _ _).trans (Nat.add_le_add hl (h.degree_le _ hb hv)))
        ((totalDegree_mul _ _).trans (Nat.add_le_add hh (l.degree_le _ hb hv))))
    · rw [Fin.cons_succ]
      exact (ih d.prefix j).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))

theorem J_degree_le (p : TupleProgram r t ι) (d : Direction r t ι) (i : ι) :
    (J p d i).totalDegree ≤ 2 ^ t := by
  rw [J_apply]
  exact formVariation_degree_le _ _ _ _ (Nat.one_le_pow _ _ (by decide))
    p.program.register_degree_le (registerDerivative_degree_le p.program d.1)

/-- A common target independent of the particular coefficient point. -/
noncomputable def boundedOutputs (r b : ℕ) (ι : Type) : Submodule ℂ (ι → Polynomials r) where
  carrier := {v | ∀ i, (v i).totalDegree ≤ b}
  add_mem' := fun {x y} hx hy i => (totalDegree_add (x i) (y i)).trans (max_le (hx i) (hy i))
  zero_mem' := by intro i; simp
  smul_mem' := fun c {_} h i => (totalDegree_smul_le c _).trans (h i)

noncomputable def boundedJ (p : TupleProgram r t ι) :
    Direction r t ι →ₗ[ℂ] boundedOutputs r (2 ^ t) ι :=
  (J p).codRestrict _ (fun d => J_degree_le p d)

theorem boundedJ_mem_range_iff (p : TupleProgram r t ι) (v : boundedOutputs r (2 ^ t) ι) :
    v ∈ LinearMap.range (boundedJ p) ↔ obstruction p v = 0 := by
  change (∃ d, boundedJ p d = v) ↔ _
  rw [obstruction_zero_iff]
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, fun i => (J_eq_dual p d i).symm.trans (congrFun (congrArg Subtype.val hd) i)⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, Subtype.ext (funext fun i => (J_eq_dual p d i).trans (hd i))⟩

/-- The degree condition holds separately in each tuple component. -/
noncomputable def boundedOutputsEquiv (r b : ℕ) (ι : Type) :
    boundedOutputs r b ι ≃ₗ[ℂ] (ι → restrictTotalDegree (Fin r) ℂ b) where
  toFun v i := ⟨v.val i, (mem_restrictTotalDegree _ _ _).mpr (v.property i)⟩
  invFun v := ⟨fun i => (v i).val, fun i => (mem_restrictTotalDegree _ _ _).mp (v i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance boundedOutputs_finite [Finite ι] : Module.Finite ℂ (boundedOutputs r b ι) :=
  Module.Finite.equiv (boundedOutputsEquiv r b ι).symm

theorem boundedJ_range_finrank (p : TupleProgram r t ι) :
    Module.finrank ℂ (LinearMap.range (boundedJ p)) = Module.finrank ℂ (LinearMap.range (J p)) := by
  rw [← Submodule.finrank_map_subtype_eq (boundedOutputs r (2 ^ t) ι), ← LinearMap.range_comp]
  rfl

end Incidence.ProductWitnessTangent
