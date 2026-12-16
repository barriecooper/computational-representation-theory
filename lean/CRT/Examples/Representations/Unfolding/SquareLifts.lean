module

public import CRT.Examples.Representations.Unfolding.SquareForest

/-! # A boundary obstruction on a well-founded forest and a feedback comparison -/

@[expose] public section

namespace Incidence.SquareForest
open PortJet Polynomial
noncomputable section
variable {R : Type} [CommRing R] {m : ℕ}

def motion (d : R) (v : Tree m) : Bank R :=
  if v.1 then (0,0,0) else (d,d,0)

theorem tangent (d : R) :
    jacobian (dag m).fullLabels rules (fun v => base 0 1 v.1) (motion d) = 0 := by
  have h := (solve_iff _ _ _ _ _ _).mp (varied (m := m) 0 1 d (fun _ => 0))
  have e : pack (velocity 0 1 d (fun _ : Fin m => 0))
      (fun v => (externalAt d (fun _ => 0) v).1)
      (fun v => (externalAt d (fun _ => 0) v).2) = motion d := by
    funext v
    simp [pack,velocity,externalAt,motion]
    split <;> simp
  rw [e] at h
  exact h

/-- Even allowing all second-order parameter and input changes, a
fixed output forbids a nonzero first-order input over a domain. -/
theorem boundary_second (d : R) (e : Tree m → Bank R) (j : Fin m) :
    rowCoeff (dag m).fullLabels rules (extendArc
      (extendArc (constantArc (fun v => base 0 1 v.1)) 1 (motion d)) 2 e) 2
      ((dag m).fullOutput j) = (e ((dag m).fullOutput j)).1 - d*d := by
  let a := extendArc (constantArc (fun v : Tree m => base (0 : R) 1 v.1)) 1 (motion d)
  have c : termAt a 0 = (fun v => base 0 1 v.1) := by
    funext v
    simp [a,termAt,extendArc,constantArc,bump]
  have h := congrFun (recurrence (dag m).fullLabels rules a 2 (by decide) e 2 le_rfl)
    ((dag m).fullOutput j)
  rw [c,ite_eq_left rfl] at h
  refine h.trans ?_
  let y := (dag m).fullOutput j
  let t : Fin 2 → R := fun i => (e ((dag m).fullPorts.operand y i)).1
  have q : rowCoeff (dag m).fullLabels rules a 2 y = -(d*d) := by
    let u : R[X] := C 0 + X^1*C d
    let z : R[X] := C 0 + X^1*C 0
    change (C (1*(0*0)) + X^1*C (0:R) -
      MvPolynomial.aeval (slots (z,z,C 1 + X^1*C 0) fun _ : Fin 2 => u) gain).coeff 2 = _
    simp [gain,slots,u,coeff_mul,Finset.Nat.antidiagonal_succ]
  change rowCoeff (dag m).fullLabels rules a 2 y + jacobian (dag m).fullLabels rules (fun v => base 0 1 v.1) e y = _
  rw [q]
  change -(d*d) + ((e y).1 - derivative gain (slots (0,0,1) fun _ => 0)
    (slots (e y) t)) = _
  have h0 := congrArg TrivSqZeroExt.snd
    (dual_eval gain (slots (0,0,(1:R)) fun _ => 0) (slots (e y) t))
  simp only [gain,map_mul,MvPolynomial.aeval_X,DualNumber.snd_mul,
    TrivSqZeroExt.fst_mul] at h0
  have zero : derivative gain (slots (0,0,1) fun _ => 0) (slots (e y) t) = 0 := by
    refine h0.symm.trans ?_
    change 1 * (0*t 1+t 0*0) + (e y).2.2 * (0*0) = 0
    ring
  rw [zero,sub_zero,add_comm]
  exact (sub_eq_add_neg _ _).symm

theorem obstructed [IsDomain R] (d : R) (hd : d ≠ 0) (j : Fin m) (e : Tree m → Bank R)
    (fixed : (e ((dag m).fullOutput j)).1 = 0) :
    rowCoeff (dag m).fullLabels rules (extendArc
      (extendArc (constantArc (fun v => base 0 1 v.1)) 1 (motion d)) 2 e) 2 ≠ 0 := by
  intro h
  have eq := boundary_second d e j
  rw [h,fixed] at eq
  change (0:R) = 0 - d*d at eq
  exact hd (by simpa using eq)

end
end Incidence.SquareForest

namespace Incidence.PortJet
open Polynomial
noncomputable section
variable {R : Type} [CommRing R]

/-- Two singular feedback components with one parameter per copy. -/
def loops : RootedPorts Bool := ⟨⟨fun _ => 1,fun v _ => v⟩,2,fun i => decide (i.val = 1)⟩

def duplicate : loops.Decorated Unit := ⟨fun _ => ()⟩

def mergeLoops : duplicate.Map feedback where
  vertex _ := ()
  arity _ := rfl
  operand _ _ := rfl
  count := rfl
  output _ := rfl
  label _ := rfl

def loopArc (d e b : Bool → R) (v : Bool) : Bank R[X] :=
  (X*C (d v) + X^2*C (e v),0,X^2*C (b v))

theorem loop_coeff (d e b : Bool → R) (v : Bool) :
    rowCoeff duplicate singular (loopArc d e b) 2 v = -(d v*d v) - b v := by
  let x := X*C (d v) + X^2*C (e v)
  let a := X^2*C (b v)
  change (x - MvPolynomial.aeval (slots (x,0,a) fun _ : Fin 1 => x) (singular () 1)).coeff 2 = _
  have eq : x - MvPolynomial.aeval (slots (x,0,a) fun _ : Fin 1 => x) (singular (R := R) () 1) =
      -(x*x) - a := by simp [singular,slots]; ring
  rw [eq,coeff_sub,coeff_neg]
  simp [x,a,coeff_mul,Finset.Nat.antidiagonal_succ,coeff_X_pow,coeff_X]

theorem loop_tangent (d e b : Bool → R) (k : ℕ) (hk : k < 2) :
    rowCoeff duplicate singular (loopArc d e b) k = 0 := by
  funext v
  let x := X*C (d v) + X^2*C (e v)
  let a := X^2*C (b v)
  change (x - MvPolynomial.aeval (slots (x,0,a) fun _ : Fin 1 => x) (singular () 1)).coeff k = 0
  have eq : x - MvPolynomial.aeval (slots (x,0,a) fun _ : Fin 1 => x) (singular (R := R) () 1) =
      -(x*x) - a := by simp [singular,slots]; ring
  rw [eq,coeff_sub,coeff_neg]
  obtain rfl|rfl : k = 0 ∨ k = 1 := by omega
  all_goals simp [x,a,coeff_mul,Finset.Nat.antidiagonal_succ,coeff_X_pow,coeff_X]

theorem free_second (d e : Bool → R) :
    rowCoeff duplicate singular (loopArc d e (fun v => -(d v*d v))) 2 = 0 := by
  funext v
  rw [loop_coeff,sub_self]
  rfl

theorem tied_second (d e : Bool → R) :
    (∃ b, rowCoeff duplicate singular (loopArc d e (fun _ => b)) 2 = 0) ↔
      d false*d false = d true*d true := by
  constructor
  · rintro ⟨b,h⟩
    have eq (v) : -(d v*d v) = b := sub_eq_zero.mp
      ((loop_coeff d e (fun _ => b) v).symm.trans (congrFun h v))
    exact neg_injective ((eq false).trans (eq true).symm)
  intro h
  refine ⟨-(d false*d false),funext fun v => ?_⟩
  rw [loop_coeff]
  cases v <;> simp [h]

end
end Incidence.PortJet
