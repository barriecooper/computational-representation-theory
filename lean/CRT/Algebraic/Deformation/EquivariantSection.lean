module

public import CRT.Algebraic.Deformation.StagedAction

/-! # Splitting the staged comparison simultaneously for a finite group -/

@[expose] public section
noncomputable section
namespace Incidence.Gluing
open LinearMap
variable {K X Y H W G : Type} [Field K] [Group G]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup H] [Module K H] [AddCommGroup W] [Module K W]
  {A : X →ₗ[K] Y} {D : X →ₗ[K] H}

/-- Actions descend from states. No separate group laws on unused output
or interface coordinates are needed. -/
def induced (ρ : G →* Module.End K X) (p : G → Comparison A D A D)
    (e : ∀ g, (p g).state = ρ g) : G →* Module.End K (Defect A D) where
  toFun g := (p g).transport
  map_one' := by
    apply LinearMap.ext
    intro q
    obtain ⟨x,rfl⟩ := represented _ _ q
    rw [Comparison.natural,e,map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro q
    obtain ⟨x,rfl⟩ := represented _ _ q
    rw [mul_apply_eq_comp,Comparison.natural,Comparison.natural,Comparison.natural,e,e,e,map_mul]
    rfl

variable [Fintype G]

/-- Average a linear section by conjugation, directly on the two quotient
spaces without extending either observer to a group algebra module. -/
theorem average_section (ρ : G →* Module.End K X) (σ : G →* Module.End K Y)
    (u : (Fintype.card G : K) ≠ 0) (L : X →ₗ[K] Y) (ontoL : Function.Surjective L)
    (eq : ∀ g x, L (ρ g x) = σ g (L x)) :
    ∃ s : Y →ₗ[K] X, (∀ y, L (s y) = y) ∧ ∀ g y, s (σ g y) = ρ g (s y) := by
  obtain ⟨b,hb⟩ := L.exists_rightInverse_of_surjective (range_eq_top.mpr ontoL)
  have r (y : Y) : L (b y) = y := LinearMap.congr_fun hb y
  let s : Y →ₗ[K] X :=
    { toFun := fun y => (Fintype.card G : K)⁻¹ • ∑ i : G, ρ i (b (σ i⁻¹ y))
      map_add' := by intros; simp [Finset.sum_add_distrib,smul_add]
      map_smul' := by
        intros
        simp only [map_smul,← Finset.smul_sum,RingHom.id_apply]
        exact smul_comm _ _ _ }
  have a (y : Y) : s y = (Fintype.card G : K)⁻¹ • ∑ i : G, ρ i (b (σ i⁻¹ y)) := rfl
  refine ⟨s,fun y => ?_,fun g y => ?_⟩
  · have h (i : G) : σ i (σ i⁻¹ y) = y := by
      rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]
      rfl
    simp only [a,map_smul,map_sum,eq,r,h,Finset.sum_const,Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul K,inv_smul_smul₀ u]
  rw [a,a,map_smul,map_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun i => ρ i (b (σ i⁻¹ (σ g y))))]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Equiv.coe_mulLeft,mul_inv_rev,← mul_apply_eq_comp,← map_mul,inv_mul_cancel_right]


/-- One section works for all elements, hence for each individual
finite-depth reflection test as well. -/
theorem split_group {B : X →ₗ[K] W}
    (ρ : G →* Module.End K X) (u : (Fintype.card G : K) ≠ 0)
    (p : G → Comparison A (D.prod B) A (D.prod B))
    (q : G → Comparison A D A D)
    (hp : ∀ g, (p g).state = ρ g) (hq : ∀ g, (q g).state = ρ g) :
    ∃ s : Defect A D →ₗ[K] Defect A (D.prod B),
      (∀ y, (first A D B).transport (s y) = y) ∧
      ∀ g y, s ((q g).transport y) = (p g).transport (s y) := by
  refine average_section (induced ρ p hp) (induced ρ q hq) u _
    (first_surjective A D B) ?_
  intro g y
  obtain ⟨x,rfl⟩ := represented _ _ y
  change (first A D B).transport ((p g).transport _) = (q g).transport _
  rw [Comparison.natural,Comparison.natural,Comparison.natural,Comparison.natural,hp,hq]
  rfl

end Incidence.Gluing
