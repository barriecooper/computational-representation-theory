module

public import CRT.Algebraic.Deformation.InterfaceMaps
public import CRT.Algebraic.Deformation.Lifting.OverlapHodge

/-! # Least mismatch and least correction in the matched fibre -/

@[expose] public section
noncomputable section
namespace Incidence.Gluing
open LinearMap

variable {K X Y H : Type} [RCLike K]
  [NormedAddCommGroup X] [InnerProductSpace K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]
  [NormedAddCommGroup H] [InnerProductSpace K H]
  (A : X →ₗ[K] Y) (D : X →ₗ[K] H)

/-- The normally projected mismatch is an actual interface vector. -/
def residual (x : X) : H :=
  let S := overlap A D
  let z : S.Z1 := ⟨D.rangeRestrict x,by simp [S,overlap]⟩
  (S.harmonicEquiv ((range S.boundary).mkQ z)).val.val.val

theorem least (x : X) :
    (∃ u, A u = A x ∧ D u = residual A D x) ∧
    ∀ v, A v = A x → ‖D v‖^2 = ‖residual A D x‖^2 + ‖D v - residual A D x‖^2 := by
  let S := overlap A D
  let z : S.Z1 := ⟨D.rangeRestrict x,by simp [S,overlap]⟩
  obtain ⟨k,h⟩ := (S.class_minimum z).1
  constructor
  · refine ⟨x-k.val,by rw [map_sub,mem_ker.mp k.property,sub_zero],?_⟩
    rw [map_sub]
    exact congrArg (fun a : S.Z1 => a.val.val) h
  intro v hv
  let d : ker A := ⟨x-v,mem_ker.mpr (by rw [map_sub,hv,sub_self])⟩
  have e : D v = D x - D d.val := by
    change D v = D x - D (x-v)
    rw [map_sub,sub_sub_cancel]
  rw [e]
  exact S.class_pythagoras z d

theorem residual_zero (x : X) : residual A D x = 0 ↔ obstruction A D x = 0 := by
  rw [vanish]
  obtain ⟨⟨u,a,b⟩,h⟩ := least A D x
  constructor
  · exact fun e => ⟨u,a,b.trans e⟩
  rintro ⟨v,hv,e⟩
  have t := h v hv
  rw [e,norm_zero,zero_sub,norm_neg] at t
  exact norm_eq_zero.mp (by nlinarith)

/-- Price the domain separately. The metric can be a weighted Euclidean
metric implemented by an injective linear embedding into the cost space. -/
theorem unique_price (x : X) (C : X →ₗ[K] H) (inj : Function.Injective C) :
    ∃! u, A u = A x ∧ ∀ v, A v = A x → ‖C u‖^2 ≤ ‖C v‖^2 := by
  obtain ⟨⟨u,a,b⟩,h⟩ := least A C x
  refine ⟨u,⟨a,fun v e => ?_⟩,?_⟩
  · rw [b,h v e]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rintro v ⟨e,m⟩
  apply inj
  rw [b]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have t := m u a
  rw [b,h v e] at t
  nlinarith

/-- Matching can only increase the optimum. Equality is decided by
the unconstrained minimizer, even when cheaper local lifts are plentiful. -/
theorem no_penalty (C : X →ₗ[K] H) (inj : Function.Injective C) (x u : X)
    (a : A u = A x) (m : ∀ v, A v = A x → ‖C u‖^2 ≤ ‖C v‖^2) :
    (∃ v, A v = A x ∧ D v = 0 ∧ ‖C v‖^2 = ‖C u‖^2) ↔ D u = 0 := by
  constructor
  · rintro ⟨v,e,d,h⟩
    have t := (unique_price A x C inj).unique
      (y₁ := v) (y₂ := u) ⟨e,fun w hw => by rw [h]; exact m w hw⟩ ⟨a,m⟩
    exact t ▸ d
  exact fun d => ⟨u,a,d,rfl⟩

end Incidence.Gluing
