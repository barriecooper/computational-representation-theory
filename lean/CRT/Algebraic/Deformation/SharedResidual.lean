module

public import CRT.Algebraic.Affine.FoldCompression
public import Mathlib.Algebra.DualNumber

/-! # Gate residuals on the reachable square and its full forest

Each use of u=x+y in v=u*u, w=v+u and output (w,u) has a separate
copy in the forest. The unused multiplication has no output path.
-/

@[expose] public section

namespace Incidence.SharedResidual

open AffineGraph

noncomputable section

/-- The first three coordinates are the x, y and u banks. The final
two are v and w. Using Unit for the bank recovers the shared circuit. -/
abbrev Values (I R : Type) := (I → R) × (I → R) × (I → R) × R × R

variable {I R : Type}

/-- Choose the two operands of the product and the direct addend in w. -/
structure Uses (I : Type) where
  left : I
  right : I
  direct : I

def shared : Uses Unit := ⟨(),(),()⟩
def expanded : Uses (Fin 4) := ⟨0,1,2⟩

/-- k scales the product without changing its ports. The original label has k=1. -/
def residual [CommRing R] (s : Uses I) (k : R) (z : Values I R) : I ⊕ Bool → R
  | .inl i => z.2.2.1 i - z.1 i - z.2.1 i
  | .inr false => z.2.2.2.1 - k * z.2.2.1 s.left * z.2.2.1 s.right
  | .inr true => z.2.2.2.2 - z.2.2.2.1 - z.2.2.1 s.direct

def copy (z : Values Unit R) : Values (Fin 4) R :=
  (fun _ => z.1 (),fun _ => z.2.1 (),fun _ => z.2.2.1 (),z.2.2.2)

def row : Fin 4 ⊕ Bool → Unit ⊕ Bool
  | .inl _ => .inl ()
  | .inr b => .inr b

theorem row_onto : Function.Surjective row := by
  rintro (⟨⟩ | b)
  · exact ⟨.inl 0,rfl⟩
  · exact ⟨.inr b,rfl⟩

theorem residual_copy [CommRing R] (k : R) (z : Values Unit R) :
    residual expanded k (copy z) = residual shared k z ∘ row := by
  funext i
  rcases i with a | (_ | _) <;> rfl

def tangent (s : Uses I) (k : ℝ) (z d : Values I ℝ) : I ⊕ Bool → ℝ
  | .inl i => d.2.2.1 i - d.1 i - d.2.1 i
  | .inr false => d.2.2.2.1 - k * (z.2.2.1 s.left * d.2.2.1 s.right +
      d.2.2.1 s.left * z.2.2.1 s.right)
  | .inr true => d.2.2.2.2 - d.2.2.2.1 - d.2.2.1 s.direct

/-- Linearization at a fixed bank of values. -/
def J (s : Uses I) (k : ℝ) (z : Values I ℝ) : Values I ℝ →ₗ[ℝ] (I ⊕ Bool → ℝ) where
  toFun := tangent s k z
  map_add' := by
    intro a b
    funext i
    rcases i with j | (_ | _) <;> simp [tangent] <;> ring
  map_smul' := by
    intro a b
    funext i
    rcases i with j | (_ | _) <;> simp [tangent] <;> ring

def dual (z d : Values I ℝ) : Values I (DualNumber ℝ) :=
  (fun i => ⟨z.1 i,d.1 i⟩,fun i => ⟨z.2.1 i,d.2.1 i⟩,
   fun i => ⟨z.2.2.1 i,d.2.2.1 i⟩,⟨z.2.2.2.1,d.2.2.2.1⟩,⟨z.2.2.2.2,d.2.2.2.2⟩)

/-- The linear map is the actual dual-number coefficient of each gate equation. -/
theorem dual_J (s : Uses I) (k : ℝ) (z d : Values I ℝ) (i : I ⊕ Bool) :
    (residual (R := DualNumber ℝ) s (⟨k,0⟩ : DualNumber ℝ) (dual z d) i).snd = J s k z d i := by
  rcases i with j | (_ | _)
  · rfl
  · change d.2.2.2.1 - (k*z.2.2.1 s.left*d.2.2.1 s.right +
        (k*d.2.2.1 s.left + 0*z.2.2.1 s.left)*z.2.2.1 s.right) = _
    simp [J,tangent]
    ring
  · rfl

theorem J_copy (k : ℝ) (z d : Values Unit ℝ) :
    J expanded k (copy z) (copy d) = J shared k z d ∘ row := by
  funext i
  rcases i with j | (_ | _) <;> rfl

/-- Pull back both arguments. Every duplicated equation contributes its weight. -/
theorem form_copy (k : ℝ) (z d e : Values Unit ℝ) (w : Fin 4 ⊕ Bool → ℝ) :
    pairing w (J expanded k (copy z) (copy d)) (J expanded k (copy z) (copy e)) =
      pairing (Graph.pushMass row w) (J shared k z d) (J shared k z e) := by
  rw [J_copy,J_copy,Graph.pushMass_pairing]

/-- At compatible assignments, zero penalty on a copied direction is exactly
the shared tangent equation when all residual weights are positive. -/
theorem solution_tangent (k : ℝ) (z d : Values Unit ℝ) (w : Fin 4 ⊕ Bool → ℝ)
    (hw : ∀ i, 0 < w i) (hz : residual shared k z = 0) :
    residual expanded k (copy z) = 0 ∧
    (pairing w (J expanded k (copy z) (copy d)) (J expanded k (copy z) (copy d)) = 0 ↔
      d ∈ LinearMap.ker (J shared k z)) := by
  rw [residual_copy,hz,form_copy,pairing_self_zero _ _ (Graph.pushMass_positive row row_onto w hw)]
  exact ⟨rfl,Iff.rfl⟩


/-- An actual solution for every choice of input and coefficient. -/
def point (x y k : ℝ) : Values Unit ℝ :=
  let u := x+y
  (fun _ => x,fun _ => y,fun _ => u,k*u*u,k*u*u+u)

theorem point_solves (x y k : ℝ) : residual shared k (point x y k) = 0 := by
  funext i
  rcases i with j | (_ | _) <;> simp [residual,point]

/-- The derivative of the repeated-operand gate includes both port contributions. -/
theorem shared_product (x y k : ℝ) (d : Values Unit ℝ) :
    J shared k (point x y k) d (.inr false) =
      d.2.2.2.1 - 2*k*(x+y)*d.2.2.1 () := by
  simp [J,tangent,point,shared]
  ring

/-- Changing only the product coefficient contributes an extra term even
when all graph endpoints and base values are held fixed. -/
theorem vary_label (k dk : ℝ) (z d : Values Unit ℝ) :
    (residual (R := DualNumber ℝ) shared ⟨k,dk⟩ (dual z d) (.inr false)).snd =
      J shared k z d (.inr false) - dk * (z.2.2.1 ())^2 := by
  change d.2.2.2.1 - (k*z.2.2.1 ()*d.2.2.1 () +
    (k*d.2.2.1 () + dk*z.2.2.1 ())*z.2.2.1 ()) = _
  simp [J,tangent,shared]
  ring

end
end Incidence.SharedResidual
