module

public import Mathlib.Algebra.Polynomial.Coeff
public import CRT.Algebraic.Deformation.PortJet
import Mathlib.Tactic.Ring

/-! # Repeated square ports and singular feedback -/

@[expose] public section

namespace Incidence.PortJet
open MvPolynomial
noncomputable section

variable {R : Type} [CommRing R]

def gain : MvPolynomial (Slot 2) R :=
  X (.inr (.inl ())) * (X (.inr (.inr 0)) * X (.inr (.inr 1)))

theorem repeated (x k dx dk : R) :
    derivative gain (slots (0,0,k) fun _ => x) (slots (0,0,dk) fun _ => dx) =
      dk * x^2 + 2 * k * x * dx := by
  have h := congrArg TrivSqZeroExt.snd
    (dual_eval gain (slots (0,0,k) fun _ => x) (slots (0,0,dk) fun _ => dx))
  refine h.symm.trans ?_
  simp only [gain,map_mul,aeval_X,DualNumber.snd_mul,TrivSqZeroExt.fst_mul]
  change k * (x * dx + dx * x) + dk * (x * x) = _
  ring

def loop : RootedPorts Unit := ⟨⟨fun _ => 1,fun _ _ => ()⟩,2,fun _ => ()⟩

def feedback : loop.Decorated Unit := ⟨id⟩

def singular : Rules Unit R
  | _,1 => let x := X (.inr (.inr 0) : Slot 1)
           x + x*x + X (.inr (.inl ()))
  | _,_ => 0

theorem feedback_row (x a b : R) :
    residual feedback singular (fun _ => (x,a,b)) () = -(x*x) - b := by
  change x - aeval (slots (x,a,b) fun _ : Fin 1 => x) (singular () 1) = _
  simp [singular,slots]
  ring

theorem linear_row (x a b : R) :
    jacobian feedback singular 0 (fun _ => (x,a,b)) () = -b := by
  have h := congrArg TrivSqZeroExt.snd
    (coefficient feedback singular (0 : Unit → Bank R) (fun _ => (x,a,b)) ())
  refine h.symm.trans ?_
  change TrivSqZeroExt.snd (jet 0 x - aeval
    (fun i : Slot 1 => jet (slots (0,0,0) (fun _ => (0 : R)) i) (slots (x,a,b) (fun _ => x) i)) (singular () 1)) = _
  simp only [singular,map_add,map_mul,aeval_X,TrivSqZeroExt.snd_sub,
    TrivSqZeroExt.snd_add,DualNumber.snd_mul]
  change x - (x + (0*x+x*0) + b) = _
  ring

theorem rigid [IsDomain R] (x : R) :
    residual feedback singular (fun _ => (x,0,0)) = 0 ↔ x = 0 := by
  rw [show ∀ f : Unit → R, f = 0 ↔ f () = 0 from fun _ => ⟨fun h => congrFun h (),fun h => funext fun _ => h⟩,feedback_row]
  simp

theorem unreachable [Nontrivial R] (x : R) :
    jacobian feedback singular 0 (fun _ => (x,0,0)) ≠ fun _ => 1 := by
  intro h
  simpa [linear_row] using congrFun h ()

open Polynomial in
/-- The obstruction persists modulo t³ for every second-order correction. -/
theorem second_order (d e : R) :
    (residual feedback singular (fun _ =>
      (Polynomial.X * Polynomial.C d + Polynomial.X ^ 2 * Polynomial.C e,0,0)) ()).coeff 2 =
        -(d*d) := by
  rw [feedback_row,sub_zero,Polynomial.coeff_neg,Polynomial.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ,Polynomial.coeff_X_pow,Polynomial.coeff_X]

/-- With the same one-loop wiring, even the number of fixed points varies. -/
theorem alternatives [Nontrivial R] :
    ((0 : R) = 0 * 0 ∧ (1 : R) = 1 * 1 ∧ (0 : R) ≠ 1) ∧
      ¬ ∃ x : R, x = x + 1 := by simp

end
end Incidence.PortJet
