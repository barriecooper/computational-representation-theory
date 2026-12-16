module

public import CRT.Algebraic.Deformation.InterfaceMetric
public import CRT.Algebraic.Deformation.StagedObstruction

/-! # Orthogonal increments of the correction cost along an interface filtration -/

@[expose] public section
noncomputable section
namespace Incidence.Gluing
open LinearMap

variable {K X Y H W Z : Type} [RCLike K]
  [NormedAddCommGroup X] [InnerProductSpace K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup H] [Module K H]
  [AddCommGroup W] [Module K W] [NormedAddCommGroup Z] [InnerProductSpace K Z]
  (A : X →ₗ[K] Y) (D : X →ₗ[K] H) (F : X →ₗ[K] W) (C : X →ₗ[K] Z)

/-- The increase in minimum cost between any two nested fibres is the
squared separation of their minimizing signals. No injectivity is needed. -/
theorem price_step {u x : X} (hu : A u = A x)
    (minimizes : ∀ v, A v = A x → ‖C u‖^2 ≤ ‖C v‖^2) (v : X) (hv : A v = A x) :
    ‖C v‖^2 = ‖C u‖^2 + ‖C (v-u)‖^2 := by
  obtain ⟨⟨b,a,e⟩,p⟩ := least A C x
  have m := minimizes b a
  rw [e,p u hu] at m
  have r : C u = residual A C x := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  rw [p v hv,map_sub,r]

/-- Compute the local, first-stage and fully matched minimum-price signals
for a feasible request. The two new charges add without a cross term. -/
theorem increments (x : X) (d : D x = 0) (f : F x = 0) :
    ∃ u v w, A u = A x ∧ A v = A x ∧ D v = 0 ∧ A w = A x ∧ D w = 0 ∧ F w = 0 ∧
      (∀ a, A a = A x → ‖C u‖^2 ≤ ‖C a‖^2) ∧
      (∀ a, A a = A x → D a = 0 → ‖C v‖^2 ≤ ‖C a‖^2) ∧
      (∀ a, A a = A x → D a = 0 → F a = 0 → ‖C w‖^2 ≤ ‖C a‖^2) ∧
      ‖C w‖^2 = ‖C u‖^2 + ‖C (v-u)‖^2 + ‖C (w-v)‖^2 ∧
      ‖C (w-u)‖^2 = ‖C (v-u)‖^2 + ‖C (w-v)‖^2 := by
  have get {B : Type} [AddCommGroup B] [Module K B] (L : X →ₗ[K] B) :
      ∃ u, L u = L x ∧ ∀ a, L a = L x → ‖C u‖^2 ≤ ‖C a‖^2 := by
    obtain ⟨⟨u,e,h⟩,p⟩ := least L C x
    exact ⟨u,e,fun a ha => by rw [h,p a ha]; exact le_add_of_nonneg_right (sq_nonneg _)⟩
  obtain ⟨u,au,mu⟩ := get A
  obtain ⟨v,av,mv⟩ := get (A.prod D)
  obtain ⟨w,aw,mw⟩ := get ((A.prod D).prod F)
  have b : A v = A x := congrArg Prod.fst av
  have c : (A.prod D) w = (A.prod D) x := congrArg Prod.fst aw
  have g : A w = A x := congrArg Prod.fst c
  refine ⟨u,v,w,au,b,(congrArg Prod.snd av).trans d,g,(congrArg Prod.snd c).trans d,
    (congrArg Prod.snd aw).trans f,mu,
    fun a ha da => mv a (Prod.ext ha (da.trans d.symm)),
    fun a ha da fa => mw a (Prod.ext (Prod.ext ha (da.trans d.symm)) (fa.trans f.symm)),?_⟩
  have h := price_step (A.prod D) C av mv w c
  rw [price_step A C au mu v b] at h
  exact ⟨h,by have k := price_step A C au mu w g; linarith⟩

end Incidence.Gluing
