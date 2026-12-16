module

public import CRT.Algebraic.Deformation.InterfaceMetric

/-! # Symmetry on the interface sequence and on its minimum-price fibres -/

@[expose] public section
noncomputable section
namespace Incidence.Gluing
open LinearMap

section Algebra
variable {K X Y H G : Type} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup H] [Module K H]
  {A : X →ₗ[K] Y} {D : X →ₗ[K] H}

/-- A compatible state projector splits the *test* into two independent
tests. No decomposition of the original program budget is assumed. -/
theorem split_test (p : Comparison A D A D) (x : X) :
    obstruction A D x = 0 ↔ obstruction A D (p.state x) = 0 ∧
      obstruction A D (x - p.state x) = 0 := by
  rw [← p.natural,map_sub,← p.natural]
  constructor
  · intro h
    simp [h]
  · rintro ⟨a,b⟩
    rwa [a,sub_zero] at b

theorem projector (p : Comparison A D A D) (idem : ∀ x, p.state (p.state x) = p.state x)
    (q : range D ⧸ range (adjust A D)) :
    p.transport (p.transport q) = p.transport q := by
  induction q using Submodule.Quotient.induction_on with
  | _ u =>
    obtain ⟨x,rfl⟩ := (show ∃ x, D.rangeRestrict x = u from u.property.imp fun _ h => Subtype.ext h)
    change p.transport (p.transport (obstruction A D x)) = p.transport (obstruction A D x)
    rw [p.natural,p.natural,idem]

variable [Group G] [Fintype G] (ρ : G →* Module.End K X)

def mean (x : X) : X := (Fintype.card G : K)⁻¹ • ∑ g, ρ g x

theorem fixed (x : X) (g : G) : ρ g (mean ρ x) = mean ρ x := by
  simp only [mean,map_smul,map_sum]
  congr 1
  exact (show ∑ i, ρ g (ρ i x) = ∑ i, ρ i x by
    simpa only [Equiv.coe_mulLeft,map_mul,mul_apply_eq_comp] using
      Equiv.sum_comp (Equiv.mulLeft g) (fun i => ρ i x))

theorem mean_value (L : X →ₗ[K] Y) (x : X) (v : Y)
    (unit : (Fintype.card G : K) ≠ 0) (h : ∀ g, L (ρ g x) = v) :
    L (mean ρ x) = v := by
  simp only [mean,map_smul,map_sum,h,Finset.sum_const,
    Finset.card_univ,← Nat.cast_smul_eq_nsmul K,inv_smul_smul₀ unit]

/-- It suffices that the orbit of a lift stays in the same matched fibre. -/
theorem invariant_lift (p : G → Comparison A D A D) (act : ∀ g, (p g).state = ρ g)
    (unit : (Fintype.card G : K) ≠ 0) (y : Y) (hy : ∀ g, (p g).output y = y)
    (x : X) (hx : A x = y) :
    obstruction A D x = 0 ↔ ∃ v, A v = y ∧ D v = 0 ∧ ∀ g, ρ g v = v := by
  rw [vanish,hx]
  constructor
  · rintro ⟨v,a,d⟩
    refine ⟨mean ρ v,mean_value ρ A v y unit ?_,mean_value ρ D v 0 unit ?_,fixed ρ v⟩
    · intro g
      rw [← act,(p g).local_eq,a,hy]
    · intro g
      rw [← act,(p g).match_eq,d,map_zero]
  exact fun ⟨v,a,d,_⟩ => ⟨v,a,d⟩

/-- Swap commutes with the sum, but over characteristic two its fixed
space maps to zero. The right hand side one has a free lift. -/
theorem modular [CharP K 2] :
    (∃ x : K × K, x.1 + x.2 = 1) ∧
    (∀ x : K × K, x.swap.1 + x.swap.2 = x.1 + x.2) ∧
    ¬ ∃ x : K × K, x.1 + x.2 = 1 ∧ x.swap = x := by
  refine ⟨⟨(1,0),add_zero _⟩,fun x => add_comm _ _,?_⟩
  rintro ⟨⟨a,b⟩,h,e⟩
  have t : b = a := congrArg Prod.fst e
  change a + b = 1 at h
  have z : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  rw [t,← two_mul,z,zero_mul] at h
  exact zero_ne_one h
end Algebra

/-- An isometric symmetry fixes the unique minimum even without averaging.
The embedding C can encode unequal positive weights. -/
theorem minimum_fixed {K X Y H : Type} [RCLike K]
    [NormedAddCommGroup X] [InnerProductSpace K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [NormedAddCommGroup H] [InnerProductSpace K H]
    (A : X →ₗ[K] Y) (C : X →ₗ[K] H) (inj : Function.Injective C) (x : X) :
    ∃ u, A u = A x ∧ (∀ v, A v = A x → ‖C u‖^2 ≤ ‖C v‖^2) ∧
      ∀ g : X → X, (∀ v, A v = A x → A (g v) = A x) →
        (∀ v, ‖C (g v)‖ = ‖C v‖) → g u = u := by
  obtain ⟨u,⟨a,m⟩,unique⟩ := unique_price A x C inj
  refine ⟨u,a,m,fun g closed iso => unique _ ⟨closed u a,fun v h => ?_⟩⟩
  rw [iso]
  exact m v h

end Incidence.Gluing
