module

public import CRT.Algebraic.Deformation.HigherResponse
public import CRT.Algebraic.Deformation.Feedback
public import CRT.Algebraic.Deformation.RepairGain
public import CRT.Execution.Observers.ReplayTransport

/-! # One charged multiplication with m output occurrences -/

@[expose] public section

namespace Incidence.SquareForest
open PortJet
noncomputable section

def dag (m : ℕ) : OperandDAG Bool Unit Unit Unit where
  rankBound := 2
  rank v := if v then 1 else 0
  node v := if v then .gate () 2 else .input ()
  operand _ _ := false
  operand_lt v i := by cases v with
    | false => exact Fin.elim0 i
    | true => decide
  outputCount := m
  output _ := true

abbrev Label := OperandNode Unit Unit Unit
variable {R : Type} [CommRing R] {m : ℕ}

def rules : Rules Label R
  | _,2 => gain
  | _,_ => MvPolynomial.X (.inl ())

abbrev Tree (m : ℕ) := Σ v, (dag m).Path v
abbrev Core (m : ℕ) := Σ v, (dag m).ReachCopy v

def index {v : Bool} : (dag m).Path v → Fin m
  | .root j => j.1
  | .step p _ => index p

def base (x k : R) (v : Bool) : Bank R :=
  if v then (k * (x*x),0,k) else (x,x,0)

def externalAt (dx : R) (dk : Fin m → R) (v : Tree m) : R × R :=
  if v.1 then (0,dk (index v.2)) else (dx,0)

def velocity (x k dx : R) (dk : Fin m → R) (v : Tree m) :=
  if v.1 then dk (index v.2)*x^2 + 2*k*x*dx else dx

theorem compatible (x k : R) :
    residual (dag m).fullLabels rules (fun v => base x k v.1) = 0 := by
  funext v
  obtain ⟨v,p⟩ := v
  cases v
  · change x - MvPolynomial.aeval (slots (x,x,0) fun _ : Fin 0 => x) (rules (.input ()) 0) = 0
    simp [rules,slots]
  change k*(x*x) - MvPolynomial.aeval (slots (k*(x*x),0,k) fun _ : Fin 2 => x)
    (rules (.gate () 2) 2) = 0
  simp [rules,gain,slots]

theorem varied (x k dx : R) (dk : Fin m → R) :
    solve (dag m).fullLabels rules ((dag m).copies_wf _ _ _)
      (fun v => base x k v.1) (externalAt dx dk) = velocity x k dx dk := by
  apply (solve_iff (dag m).fullLabels rules ((dag m).copies_wf _ _ _) _ _ _).mpr
  funext v
  obtain ⟨v,p⟩ := v
  cases v
  · change dx - derivative (rules (.input ()) 0) (slots (x,x,0) fun _ => x)
      (slots (dx,dx,0) fun _ => dx) = 0
    have h := dual_eval (rules (.input ()) 0) (slots (x,x,0) fun _ => x)
      (slots (dx,dx,0) fun _ => dx)
    rw [show (rules (.input ()) 0 : MvPolynomial (Slot 0) R) = MvPolynomial.X (.inl ()) from rfl,
      MvPolynomial.aeval_X] at h
    exact sub_eq_zero.mpr (congrArg TrivSqZeroExt.snd h)
  change dk (index p)*x^2 + 2*k*x*dx -
    derivative gain (slots (0,0,k) fun _ => x) (slots (0,0,dk (index p)) fun _ => dx) = 0
  rw [repeated,sub_self]

theorem outputs (x k dx : R) (dk : Fin m → R) (j : Fin m) :
    read (dag m).fullLabels rules ((dag m).copies_wf _ _ _)
      (fun v => base x k v.1) (externalAt dx dk) j =
      dk j*x^2 + 2*k*x*dx := by
  unfold PortJet.read
  exact congrFun (varied x k dx dk) ((dag m).fullOutput j)

def tied (dx dk : R) (v : Core m) : R × R := if v.1 then (0,dk) else (dx,0)

theorem shared (x k dx dk : R) (j : Fin m) :
    read (dag m).coveredLabels rules ((dag m).copies_wf _ _ _)
      (fun v => base x k v.1) (tied dx dk) j =
      dk*x^2 + 2*k*x*dx := by
  rw [← (dag m).forest_response]
  exact outputs x k dx (fun _ => dk) j

/-- Read the eliminated response to independent root perturbations. -/
def gains (m : ℕ) (x k : R) : (Fin m → R) →ₗ[R] (Fin m → R) :=
  (PortJet.read (dag m).fullLabels rules ((dag m).copies_wf _ _ _)
    (fun v => base x k v.1)).comp
    ({ toFun := externalAt 0
       map_add' := by intros; funext v; simp [externalAt]; split <;> simp
       map_smul' := by intros; funext v; simp [externalAt] } :
       (Fin m → R) →ₗ[R] External (Tree m) R)

/-- Each root gain is multiplied by the square of the common input. -/
theorem gains_apply (x k : R) (u : Fin m → R) (j : Fin m) :
    gains m x k u j = u j*x^2 := by
  exact (outputs x k 0 u j).trans (by ring)

/-- Unit input identifies the independent gains with their readings. -/
theorem independent (k : R) (u : Fin m → R) : gains m 1 k u = u := by
  funext j; simp [gains_apply]

def diagonal (m : ℕ) (k : R) := (gains m 1 k).comp (copy R R (fun _ => ()))

theorem diag_apply (k : R) (u : Unit → R) (j : Fin m) :
    diagonal m k u j = u () := by
  unfold diagonal
  rw [LinearMap.comp_apply,independent]
  rfl

theorem strict [Nontrivial R] (k : R) :
    (diagonal 2 k).range < (gains 2 1 k).range := by
  refine lt_of_le_not_ge (image_le _ _) ?_
  intro h
  let u : Fin 2 → R := fun j => if j = 0 then 0 else 1
  obtain ⟨x,e⟩ := h (show u ∈ (gains 2 1 k).range from ⟨u,independent k u⟩)
  have eq := (congrFun e 0).symm.trans
    ((diag_apply k x 0).trans ((diag_apply k x 1).symm.trans (congrFun e 1)))
  simp [u] at eq

theorem no_gain (k : R) : (diagonal 1 k).range = (gains 1 1 k).range := by
  refine le_antisymm (image_le _ _) ?_
  intro y _
  refine ⟨fun _ => y 0,funext fun j => ?_⟩
  rw [diag_apply,Subsingleton.elim j 0]

open AffineGraph SemanticEnergy

/-- For target (1,0), weights (a,b), untying removes exactly ab/(a+b).
The computation uses the actual two-root gain map. -/
theorem two_cost (a b k : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let w : Fin 2 → ℝ := fun j => if j = 0 then a else b
    let r : Fin 2 → ℝ := fun j => if j = 0 then 1 else 0
    let d := r - diagonal 2 k (fun _ => a/(a+b))
    Gain (gains 2 1 k) (diagonal 2 k) w d d ∧ pairing w d d = a*b/(a+b) := by
  intro w r d
  have nz := (add_pos ha hb).ne'
  refine ⟨⟨⟨d,independent k d⟩,?_,?_⟩,?_⟩
  · intro x
    simp [pairing,Fin.sum_univ_two,d,r,w,diag_apply]
    field_simp
    ring
  · intro u
    simp [pairing]
  simp [pairing,Fin.sum_univ_two,d,r,w,diag_apply]
  field_simp
  ring

end
end Incidence.SquareForest
