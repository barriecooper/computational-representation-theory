module

public import CRT.Algebraic.Observation.WirePartner

/-!
# Exact reduction of the operator ball

One adversarial rank-at-most-one change per tested vector suffices.
The retained plane in the other direction can be selected once for all fields.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Monitor
open Matrix Module
open scoped InnerProductSpace
variable {n k l : ℕ} {J A D : Sq n} {M W : Table n} {a b τ ε r : ℝ}
open LinearMap

/-- Realize any single nominal cone test inside the field ball. -/
theorem moveToCut (ht : 0 ≤ τ) (he : 0 ≤ ε) (x y : Fin n → ℂ)
    (d : response M x y ≤ (τ+ε)*size x y) :
    ∃ W, Near M W ε ∧ response W x y ≤ τ*size x y := by
  let z := pack x y
  let v := M.toEuclideanLin z
  change ‖v‖ ≤ (τ+ε)*‖z‖ at d
  by_cases p : 0 < (τ+ε)*‖z‖
  swap
  · refine ⟨M,?_,d.trans ((le_of_not_gt p).trans (mul_nonneg ht (norm_nonneg _)))⟩
    intro u w
    simpa [amp] using mul_nonneg he (show 0 ≤ size u w from norm_nonneg _)
  have nz : 0 < ‖z‖ := pos_of_mul_pos_right p (by linarith)
  have t : 0 < τ+ε := pos_of_mul_pos_left p (norm_nonneg _)
  let c := ε/(τ+ε)
  have hc : 0 ≤ c := div_nonneg he t.le
  have tc : c*(τ+ε) = ε := div_mul_cancel₀ _ t.ne'
  have upper : 0 ≤ 1-c := by nlinarith
  let f := ((innerₛₗ ℂ z).smulRight (((c/‖z‖^2:ℝ):ℂ) • v))
  let W := M - Matrix.toEuclideanLin.symm f
  have eq (u : Wires n) : W.toEuclideanLin u = M.toEuclideanLin u - f u := by
    simp [W]
  refine ⟨W,?_,?_⟩
  · intro u w
    let i := pack u w
    rw [amp,WithLp.toLp_sub]
    change ‖M.toEuclideanLin i - W.toEuclideanLin i‖ ≤ ε * ‖i‖
    rw [eq,sub_sub_cancel]
    change ‖⟪z,i⟫_ℂ • (((c/‖z‖^2:ℝ):ℂ) • v)‖ ≤ _
    rw [norm_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (‖z‖*‖i‖)*(c/‖z‖^2*((τ+ε)*‖z‖)) := by
        gcongr
        exact norm_inner_le_norm _ _
      _ = ε*‖i‖ := by field_simp; linear_combination ‖i‖*tc
  change ‖W.toEuclideanLin z‖ ≤ τ*‖z‖
  rw [eq]
  have fz : f z = (c:ℂ) • v := by
    change ⟪z,z⟫_ℂ • (((c/‖z‖^2:ℝ):ℂ) • v) = _
    rw [inner_self_eq_norm_sq_to_K,smul_smul]
    push_cast
    congr 1
    have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast nz.ne'
    field_simp
    exact mul_comm _ _
  change ‖v - f z‖ ≤ _
  rw [fz,← one_smul ℂ v,smul_smul,mul_one,← sub_smul,norm_smul,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg upper]
  exact (mul_le_mul_of_nonneg_left d upper).trans (by linear_combination -‖z‖*tc)

/-- Rank supplies the retained dimensions. The universal guard then
requires exactly the nominal cone with the two radii added. -/
theorem fieldIff (ht : 0 ≤ τ) (he : 0 ≤ ε) (small : ε ≤ τ)
    (room : l + M.rank ≤ 2*n) :
    (∀ W, Near M W ε → Contract W J l a b τ r) ↔
      ∀ x y, response M x y ≤ (τ+ε)*size x y →
        loss J a b x y ≤ r * (energy x + energy y) := by
  constructor
  · intro pass x y d
    obtain ⟨W,e,h⟩ := moveToCut ht he x y d
    exact (pass W e).2 x y h
  intro pass W e
  have safe := fun x y h => pass x y (e.shift h)
  refine ⟨?_,safe⟩
  let K := ker M.mulVecLin
  have m := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + finrank ℂ K = _ at m
  rw [Module.finrank_pi,Fintype.card_sum,Fintype.card_fin] at m
  have width : finrank ℂ (Fin l → ℂ) ≤ finrank ℂ K := by
    rw [Module.finrank_pi,Fintype.card_fin]
    omega
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp width
  let X := (funLeft ℂ ℂ (@Sum.inl (Fin n) (Fin n))).comp (K.subtype.comp f)
  let Y := (funLeft ℂ ℂ (@Sum.inr (Fin n) (Fin n))).comp (K.subtype.comp f)
  have quiet (v) : response W (X v) (Y v) ≤ τ * size (X v) (Y v) := by
    have eq : M *ᵥ Sum.elim (X v) (Y v) = 0 := by
      rw [show Sum.elim (X v) (Y v) = (f v).val by funext i; cases i <;> rfl]
      exact (f v).property
    have d := e.symm (X v) (Y v)
    rw [eq,sub_zero] at d
    exact d.trans (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  refine ⟨X,Y,?_,quiet,fun v => safe _ _ (quiet v)⟩
  intro u v h
  apply hf
  apply Subtype.ext
  funext i
  cases i with
  | inl i => exact congrFun (congrArg Prod.fst h) i
  | inr i => exact congrFun (congrArg Prod.snd h) i

end Incidence.Pure.Monitor
