module

public import CRT.Algebraic.Deformation.InterfaceSymmetry
public import CRT.Algebraic.Deformation.StagedPrice

/-! # When splitting a signal also splits its minimum price -/

@[expose] public section
noncomputable section
namespace Incidence.Gluing
open LinearMap
open scoped InnerProductSpace
variable {K X Y H Z : Type} [RCLike K]
  [NormedAddCommGroup X] [InnerProductSpace K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup H] [Module K H]
  [NormedAddCommGroup Z] [InnerProductSpace K Z]
  {A : X →ₗ[K] Y} {D : X →ₗ[K] H}
  (p : Comparison A D A D) (C : X →ₗ[K] Z)

/-- The cost is on state directions. Matching is imposed before minimization. -/
def Optimal (A : X →ₗ[K] Y) (D : X →ₗ[K] H) (C : X →ₗ[K] Z) (x : X) : Prop :=
  D x = 0 ∧ ∀ y, A y = A x → D y = 0 → ‖C x‖^2 ≤ ‖C y‖^2

/-- A competitor for either part can be projected to that part at no
extra cost. The retained part then completes it to a global competitor. -/
theorem split_price (idem : ∀ x, p.state (p.state x) = p.state x)
    (orth : ∀ x y, ⟪C (p.state x),C (y-p.state y)⟫_K = 0)
    (x : X) (m : Optimal A D C x) :
    Optimal A D C (p.state x) ∧ Optimal A D C (x-p.state x) ∧
      ‖C x‖^2 = ‖C (p.state x)‖^2 + ‖C (x-p.state x)‖^2 := by
  have add (a b : X) :
      ‖C (p.state a + (b-p.state b))‖^2 = ‖C (p.state a)‖^2 + ‖C (b-p.state b)‖^2 := by
    rw [map_add]
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (orth a b)
  have e (a : X) := add a a
  simp only [add_sub_cancel] at e
  have d := m.1
  have closed (v : X) (h : D v = 0) : D (p.state v) = 0 := by
    rw [p.match_eq,h,map_zero]
  refine ⟨⟨closed x d,?_⟩,⟨by rw [map_sub,d,closed x d,sub_self],?_⟩,e x⟩
  · intro y hy dy
    have a : A (p.state y) = A (p.state x) := by
      rw [p.local_eq y,hy,← p.local_eq,idem]
    have t := m.2 (p.state y + (x-p.state x))
      (by rw [map_add,map_sub,a,add_sub_cancel])
      (by rw [map_add,map_sub,closed y dy,closed x d,d]; simp)
    rw [add,e x] at t
    apply (le_of_add_le_add_right t).trans
    rw [e y]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · intro y hy dy
    have a : A (p.state y) = 0 := by
      rw [p.local_eq y,hy,← p.local_eq,map_sub,idem,sub_self,map_zero]
    have t := m.2 (p.state x + (y-p.state y))
      (by rw [map_add,map_sub,a,sub_zero,hy,map_sub,add_sub_cancel])
      (by rw [map_add,map_sub,closed y dy,closed x d,dy]; simp)
    rw [add,e x] at t
    apply (le_of_add_le_add_left t).trans
    rw [e y]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem independent_minima (idem : ∀ x, p.state (p.state x) = p.state x)
    (orth : ∀ x y, ⟪C (p.state x),C (y-p.state y)⟫_K = 0) (x : X) :
    Optimal A D C x ↔ Optimal A D C (p.state x) ∧ Optimal A D C (x-p.state x) := by
  constructor
  · intro h
    have t := split_price p C idem orth x h
    exact ⟨t.1,t.2.1⟩
  rintro ⟨⟨d,a⟩,⟨e,b⟩⟩
  rw [map_sub,d,sub_zero] at e
  refine ⟨e,fun y hy dy => ?_⟩
  have de : D (p.state y) = 0 := by rw [p.match_eq,dy,map_zero]
  have ae : A (p.state y) = A (p.state x) := by rw [p.local_eq,p.local_eq,hy]
  have t := add_le_add (a _ ae de) (b (y-p.state y)
    (by rw [map_sub,map_sub,ae,hy]) (by rw [map_sub,dy,de,sub_self]))
  have eq (z : X) : ‖C z‖^2 = ‖C (p.state z)‖^2 + ‖C (z-p.state z)‖^2 := by
    simpa only [← map_add,add_sub_cancel,pow_two] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (orth z z)
  rw [eq x,eq y]
  exact t

end Incidence.Gluing
