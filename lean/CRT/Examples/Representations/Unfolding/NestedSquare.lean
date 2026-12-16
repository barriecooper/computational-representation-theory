module

public import CRT.Examples.Representations.Unfolding.SquareForest
public import CRT.Examples.Representations.Unfolding.ReplayFrontier

/-! # A marked arithmetic witness for (x²,x⁴) -/

@[expose] public section

namespace Incidence.NestedSquare
open PortJet SquareForest

def tower : OperandDAG (Fin 3) Unit Unit Unit where
  rankBound := 3
  rank := id
  node v := if v = 0 then .input () else .gate () 2
  operand v _ := v - 1
  operand_lt v i := by
    match v with
    | 0 => exact Fin.elim0 i
    | 1 => decide
    | 2 => decide
  outputCount := 2
  output j := j.succ

abbrev Tree := Σ v, tower.Path v
abbrev Core := Σ v, tower.ReachCopy v

def root {v} : tower.Path v → Fin 2
  | .root j => j.1
  | .step p _ => root p

variable {R : Type} [CommRing R]

def point (x : R) : Fin 3 → Bank R
  | 0 => (x,x,0)
  | 1 => (x^2,0,1)
  | 2 => (x^4,0,1)

theorem compatible (x : R) :
    residual tower.fullLabels rules (fun v => point x v.1) = 0 := by
  funext v
  obtain ⟨v,p⟩ := v
  match v with
  | 0 =>
    change x - MvPolynomial.aeval (slots (x,x,0) fun _ : Fin 0 => x^4) (rules (R := R) (.input ()) 0) = 0
    simp [rules,slots]
  | 1 =>
    change x^2 - MvPolynomial.aeval (slots (x^2,0,1) fun _ : Fin 2 => x) gain = 0
    simp [gain,slots,pow_two]
  | 2 =>
    change x^4 - MvPolynomial.aeval (slots (x^4,0,1) fun _ : Fin 2 => x^2) gain = 0
    simp [gain,slots]
    ring

/-- Inner gains are tied within an output tree but can vary between roots.
The input and the outer gain are held fixed. -/
def vary (u : Fin 2 → R) (v : Tree) : R × R :=
  (0,if v.1 = 1 then u (root v.2) else 0)

def speed (x : R) (u : Fin 2 → R) (v : Tree) :=
  match v.1 with
  | 0 => 0
  | 1 => u (root v.2)*x^2
  | 2 => 2*x^4*u (root v.2)

theorem velocities (x : R) (u : Fin 2 → R) :
    solve tower.fullLabels rules (tower.copies_wf _ _ _)
      (fun v => point x v.1) (vary u) = speed x u := by
  apply (solve_iff tower.fullLabels rules (tower.copies_wf _ _ _) _ _ _).mpr
  funext v
  obtain ⟨v,p⟩ := v
  match v with
  | 0 =>
    change 0 - derivative (rules (.input ()) 0) (slots (x,x,0) fun _ => x^4) (slots (0,0,0) fun _ => 2*x^4*u (root p)) = 0
    have e : (slots (0,0,0) (fun _ : Fin 0 => 2*x^4*u (root p))) = 0 := by
      funext i; rcases i with _|(_|i) <;> first | rfl | exact Fin.elim0 i
    rw [e,map_zero,sub_zero]
  | 1 =>
    change u (root p)*x^2 - derivative gain (slots (0,0,1) fun _ => x)
      (slots (0,0,u (root p)) fun _ => 0) = 0
    rw [repeated]
    ring
  | 2 =>
    change 2*x^4*u (root p) - derivative gain (slots (0,0,1) fun _ => x^2)
      (slots (0,0,0) fun _ => u (root p)*x^2) = 0
    rw [repeated]
    ring

noncomputable def responseAt (x : R) (u : Fin 2 → R) : Fin 2 → R :=
  PortJet.read tower.fullLabels rules (tower.copies_wf _ _ _)
    (fun v => point x v.1) (vary u)

theorem values (x : R) (u : Fin 2 → R) :
    responseAt x u 0 = u 0*x^2 ∧ responseAt x u 1 = 2*x^4*u 1 :=
  ⟨congrFun (velocities x u) (tower.fullOutput (0 : Fin 2)),congrFun (velocities x u) (tower.fullOutput (1 : Fin 2))⟩

noncomputable def tiedAt (x a : R) : Fin 2 → R :=
  PortJet.read tower.coveredLabels rules (tower.copies_wf _ _ _)
    (fun v => point x v.1) (fun v => (0,if v.1 = 1 then a else 0))

theorem pull (x a : R) : responseAt x (fun _ => a) = tiedAt x a :=
  tower.forest_response rules (fun v => point x v.1) (fun v => (0,if v.1 = 1 then a else 0))

theorem separation (x : R) (hx : 2*x^4 ≠ 0) :
    ¬ ∃ a, tiedAt x a = responseAt x (fun j => if j = 0 then 0 else 1) := by
  rintro ⟨a,h⟩
  rw [← pull] at h
  have e := congrFun h 0
  have f := congrFun h 1
  rw [(values _ _).1,(values _ _).1] at e
  rw [(values _ _).2,(values _ _).2] at f
  simp at e f
  apply hx
  rw [← f,show 2*x^4*a = 2*x^2*(a*x^2) by ring,e,mul_zero]

theorem collapsed (x : R) (hx : 2*x^4 = 0) (u : Fin 2 → R) :
    responseAt x u = tiedAt x (u 0) := by
  rw [← pull]
  funext j
  match j with
  | 0 => rw [(values _ _).1,(values _ _).1]
  | 1 => rw [(values _ _).2,(values _ _).2,hx,zero_mul,zero_mul]

end Incidence.NestedSquare
