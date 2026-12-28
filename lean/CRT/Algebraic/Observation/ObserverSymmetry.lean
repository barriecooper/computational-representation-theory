module

public import CRT.Algebraic.Observation.ObserverChange

/-!
# Finite symmetry preserves the normal-class criterion

Average the generalized inverse, which is a linear map even when the
correction is quadratic. Use `symmetricExtension` with the difference
of two equivariant quadratic coefficients.
-/

@[expose] public section
noncomputable section
namespace Incidence.Jet
open LinearMap
variable {G W Y : Type} [Group G] [Fintype G]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
  (ρ : G →* Module.End ℂ W) (σ : G →* Module.End ℂ Y)

/-- Average over conjugates. The velocity need not be onto or injective. -/
theorem equivariantSection (L : W →ₗ[ℂ] Y) (lin : ∀ g x, L (ρ g x) = σ g (L x)) :
    ∃ R : Y →ₗ[ℂ] W, (∀ x, L (R (L x)) = L x) ∧ ∀ g y, R (σ g y) = ρ g (R y) := by
  obtain ⟨b,h⟩ := sectionOnImage L
  let R : Y →ₗ[ℂ] W :=
    { toFun := fun y => (Fintype.card G : ℂ)⁻¹ • ∑ i : G, ρ i (b (σ i⁻¹ y))
      map_add' := by intros; simp [Finset.sum_add_distrib,smul_add]
      map_smul' := by
        intros
        simp only [map_smul,← Finset.smul_sum,RingHom.id_apply]
        exact smul_comm _ _ _ }
  have a (y : Y) : R y = (Fintype.card G : ℂ)⁻¹ • ∑ i : G, ρ i (b (σ i⁻¹ y)) := rfl
  refine ⟨R,fun x => ?_,fun g y => ?_⟩
  · have term (i : G) : L (ρ i (b (σ i⁻¹ (L x)))) = L x := by
      rw [lin,← lin i⁻¹ x,h,lin,← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]
      rfl
    have u : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [a,map_smul,map_sum,term,Finset.sum_const,Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ u]
  rw [a,a,map_smul,map_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun i => ρ i (b (σ i⁻¹ (σ g y))))]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Equiv.coe_mulLeft,mul_inv_rev,← mul_apply_eq_comp,← map_mul,inv_mul_cancel_right]

/-- For finite complex representations the same mixed restriction is
complete even when the target correction must intertwine the actions. -/
theorem symmetricExtension (L : W →ₗ[ℂ] Y) (lin : ∀ g x, L (ρ g x) = σ g (L x))
    (F : Coeff W Y) (sym : ∀ x y, F x y = F y x)
    (eqv : ∀ g x y, F (ρ g x) (ρ g y) = σ g (F x y)) :
    (∃ B : Coeff Y Y, (∀ u v, B u v = B v u) ∧
      (∀ g u v, B (σ g u) (σ g v) = σ g (B u v)) ∧
      ∀ x y, (range L).mkQ (F x y) = (range L).mkQ (B (L x) (L y))) ↔
    ∀ x, L x = 0 → ∀ y, (range L).mkQ (F x y) = 0 := by
  constructor
  · rintro ⟨B,s,_,h⟩
    exact (normalClass L F sym).mp ⟨B,s,h⟩
  · intro h
    obtain ⟨R,s,e⟩ := equivariantSection ρ σ L lin
    refine ⟨pull F R,fun u v => sym _ _,?_,extendNormal L F sym R s h⟩
    intro g u v
    change F (R (σ g u)) (R (σ g v)) = σ g (F (R u) (R v))
    rw [e,e,eqv]

end Incidence.Jet
