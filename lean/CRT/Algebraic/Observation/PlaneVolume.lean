module

public import CRT.Algebraic.Observation.FrameMoment

/-!
# Comparing volumes on subspaces

Cut out the first singular directions to test a lower bound.
Restriction can only decrease each singular value. The Gram
determinant measures squared volume without choosing an orientation.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure
open Module LinearMap Finset
open scoped InnerProductSpace

variable {n l : ℕ} {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

private theorem expansion (F : E →ₗ[ℂ] Port n) (d : finrank ℂ E = l) :
    ∃ b : OrthonormalBasis (Fin l) ℂ E, ∀ x,
      ‖F x‖^2 = ∑ i, ‖⟪x,b i⟫_ℂ‖^2 * (F.singularValues i ^ 2) := by
  let h := F.isSymmetric_adjoint_comp_self
  refine ⟨h.eigenvectorBasis d, eigExpansion F _ (fun i => ?_)⟩
  rw [F.sq_singularValues_fin d]
  exact h.apply_eigenvectorBasis d i

private def tests {ι : Type} (x : ι → E) : E →ₗ[ℂ] (ι → ℂ) :=
  LinearMap.pi fun i => (innerₛₗ ℂ (x i))

omit [FiniteDimensional ℂ E] in
private theorem zeroTests {ι : Type} (b : ι → E) (x : E) (h : tests b x = 0) (i : ι) :
    ‖⟪x,b i⟫_ℂ‖ = 0 := by
  rw [norm_inner_symm,show ⟪b i,x⟫_ℂ = 0 from congrFun h i,norm_zero]

/-- Lower min-max test on an injected plane. -/
theorem singularTest {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (F : E →ₗ[ℂ] Port n) (X : V →ₗ[ℂ] E) (u : Function.Injective X)
    {i : ℕ} (a : i < finrank ℂ V) {c : ℝ}
    (v : ∀ w, c^2 * ‖X w‖^2 ≤ ‖F (X w)‖^2) : c ≤ F.singularValues i := by
  have e := (finrank_le_finrank_of_injective u)
  obtain ⟨b,t⟩ := expansion F rfl
  let j (m : Fin i) : Fin (finrank ℂ E) := ⟨m.val,by omega⟩
  let T := (tests (b ∘ j)).comp X
  have ne : ¬ Function.Injective T := by
    intro g
    have := finrank_le_finrank_of_injective g
    simp only [Module.finrank_pi,Fintype.card_fin] at this
    omega
  obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt LinearMap.ker_eq_bot.mp ne)
  have z : 0 < ‖X w‖^2 := by
    have : X w ≠ 0 := fun g => nw (u (g.trans (map_zero X).symm))
    positivity
  apply le_of_sq_le_sq _ (F.singularValues_nonneg i)
  apply le_of_mul_le_mul_right _ z
  apply (v w).trans
  rw [t,← b.sum_sq_norm_inner_left,Finset.mul_sum]
  apply sum_le_sum
  intro r _
  by_cases m : r.val < i
  · have p : ‖⟪X w,b r⟫_ℂ‖ = 0 := zeroTests (b ∘ j) (X w) (mem_ker.mp hw) ⟨r.val,m⟩
    rw [p,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero]
  rw [mul_comm (F.singularValues i ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (F.singularValues_nonneg _)
    (F.singularValues_antitone (not_lt.mp m)) _) (sq_nonneg _)

private theorem topSpace (G : E →ₗ[ℂ] Port n) (i : ℕ) (hi : i < finrank ℂ E) :
    ∃ W : Submodule ℂ E, i < finrank ℂ W ∧
      ∀ w : W, G.singularValues i ^ 2 * ‖w.val‖^2 ≤ ‖G w.val‖^2 := by
  obtain ⟨b,t⟩ := expansion G rfl
  let j (r : Fin (finrank ℂ E - (i+1))) : Fin (finrank ℂ E) := ⟨i+1+r.val,by omega⟩
  let T := tests (b ∘ j)
  have h := T.finrank_range_add_finrank_ker
  have u := (T.range).finrank_le
  simp only [Module.finrank_pi,Fintype.card_fin] at u
  refine ⟨ker T,by omega,fun w => ?_⟩
  rw [t,← b.sum_sq_norm_inner_left,Finset.mul_sum]
  apply sum_le_sum
  intro r _
  by_cases m : i < r.val
  · let l : Fin (finrank ℂ E - (i+1)) := ⟨r.val-(i+1),by omega⟩
    have a := zeroTests (b ∘ j) w.val (mem_ker.mp w.property) l
    rw [Function.comp_apply,show j l = r by apply Fin.ext; simp only [j,l]; omega] at a
    rw [a,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero]
  rw [mul_comm (G.singularValues i ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.singularValues_nonneg _)
    (G.singularValues_antitone (not_lt.mp m)) _) (sq_nonneg _)

/-- A contraction on either side cannot increase individual singular
values, including beyond the smaller dimension. -/
theorem contractSingular {m : ℕ} (F : Port m →ₗ[ℂ] Port m) (G : E →ₗ[ℂ] Port n)
    (L : E →ₗ[ℂ] Port m) (a : ∀ x, ‖L x‖ ≤ ‖x‖) (b : ∀ x, ‖G x‖ ≤ ‖F (L x)‖)
    (i : ℕ) : G.singularValues i ≤ F.singularValues i := by
  by_cases pos : 0 < G.singularValues i
  case neg => exact (not_lt.mp pos).trans (F.singularValues_nonneg i)
  have hi : i < finrank ℂ E := by
    by_contra! g
    rw [G.singularValues_of_finrank_le g] at pos
    exact lt_irrefl _ pos
  obtain ⟨W,w,q⟩ := topSpace G i hi
  have j : Function.Injective (L.comp W.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have c : L x.val = 0 := mem_ker.mp hx
    have r := (q x).trans (pow_le_pow_left₀ (norm_nonneg _) (b x.val) 2)
    rw [c,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)] at r
    change x = 0
    by_contra g
    have nz : x.val ≠ 0 := fun e => g (Subtype.ext e)
    exact (not_lt.mpr r) (by positivity)
  exact singularTest F _ j w fun x =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (a x.val) 2)
      (sq_nonneg _)).trans ((q x).trans (pow_le_pow_left₀ (norm_nonneg _) (b x.val) 2))

/-- Singular values decrease on restricting the domain. -/
theorem restrictSingular (F : Port n →ₗ[ℂ] Port n) (L : E →ₗ[ℂ] Port n)
    (iso : ∀ x, ‖L x‖ = ‖x‖) (i : ℕ) :
    (F.comp L).singularValues i ≤ F.singularValues i :=
  contractSingular (n := n) (E := E) F (F.comp L) L (fun x => (iso x).le) (fun _ => le_rfl) i

/-- Squared volume multiplier in the induced metrics. -/
def volumeSq (F : E →ₗ[ℂ] H) := ‖(F.adjoint.comp F).det‖

/-- Gram volume is the product of squared singular values. -/
theorem volumeProd (F : E →ₗ[ℂ] H) (d : finrank ℂ E = l) :
    volumeSq F = ∏ i : Fin l, F.singularValues i ^ 2 := by
  rw [volumeSq,F.isSymmetric_adjoint_comp_self.det_eq_prod_eigenvalues d,norm_prod]
  apply prod_congr rfl
  intro i _
  rw [← F.sq_singularValues_fin d,RCLike.norm_ofReal,abs_of_nonneg (sq_nonneg _)]

/-- Changing parameter space multiplies both squared volumes by
the same Gram factor, even across different inner product spaces. -/
theorem volumeChange (F : H →ₗ[ℂ] Port n) (e : E ≃ₗ[ℂ] H) :
    volumeSq (F.comp e.toLinearMap) = volumeSq e.toLinearMap * volumeSq F := by
  have b : (F.comp e.toLinearMap).adjoint.comp (F.comp e.toLinearMap) =
      (e.toLinearMap.adjoint.comp e.toLinearMap).comp
        (e.symm.toLinearMap.comp ((F.adjoint.comp F).comp e.toLinearMap)) := by
    rw [adjoint_comp]
    ext x : 1
    simp
  unfold volumeSq
  rw [b,det_comp,norm_mul]
  exact congrArg (fun z : ℂ => ‖(e.toLinearMap.adjoint.comp e.toLinearMap).det‖ * ‖z‖)
    (det_conj (F.adjoint.comp F) e.symm)

/-- On the graph of an isomorphism the two parameter factors cancel. -/
theorem volumePair (A B : E →ₗ[ℂ] Port n) (D C : H →ₗ[ℂ] Port n)
    (e : E ≃ₗ[ℂ] H) (a : A = -(C.comp e.toLinearMap)) (b : B = -(D.comp e.toLinearMap)) :
    volumeSq A * volumeSq D = volumeSq B * volumeSq C := by
  have u (M : E →ₗ[ℂ] Port n) : volumeSq (-M) = volumeSq M := by
    simp [volumeSq]
  rw [a,b,u,u,volumeChange,volumeChange]
  ring

end Incidence.Pure
