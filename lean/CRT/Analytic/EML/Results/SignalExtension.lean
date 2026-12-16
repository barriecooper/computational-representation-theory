module

public import CRT.Analytic.EML.Results.SharedCorrection
public import CRT.Algebraic.Deformation.ShearDefect

/-! # Transfer of a nonsplit signal extension to holomorphic substitutions -/

@[expose] public section
noncomputable section
namespace Incidence.GermCorrection.SignalExtension
open Gluing Gluing.Shear BilinearTensor

def ports : Pair →ₗ[ℂ] (Bool → ℂ) :=
  LinearMap.pi fun b => if b then right else left

variable (f h : Bool → ℂ → ℂ)

def ratio := deriv (f true) (h true 0) / deriv (f false) (h false 0)

/-- Change of scale between the two observable coefficient axes. -/
def outputShift : Module.End ℂ (Bool → ℂ) :=
  LinearMap.pi fun b => if b then ratio f h • LinearMap.proj false else 0

theorem commute (a : deriv (f false) (h false 0) ≠ 0) (x : Pair) :
    response f h ports (Shear.shift x) = outputShift f h (response f h ports x) := by
  funext b
  cases b
  · change _ * (0 : ℂ) = 0
    exact mul_zero _
  · change deriv (f true) (h true 0) * x.1 = ratio f h *
      (deriv (f false) (h false 0) * x.1)
    rw [← mul_assoc,ratio,div_mul_cancel₀ _ a]

theorem faithful (a : ∀ i, deriv (f i) (h i 0) ≠ 0) :
    Function.Injective (response f h ports) := by
  intro x z e
  exact Prod.ext (mul_left_cancel₀ (a false) (congrFun e false))
    (mul_left_cancel₀ (a true) (congrFun e true))

/-- Changing the input slot by the shear realizes the corresponding change
of output increment. The conditional quantifies over all realizing germs. -/
theorem change_signal (hh : ∀ i, AnalyticAt ℂ (h i) 0)
    (hf : ∀ i, AnalyticAt ℂ (f i) (h i 0)) (a : deriv (f false) (h false 0) ≠ 0)
    {n : ℕ} (hn : 0 < n) (x : Pair) (y : Bool → ℂ) (r : Realizes f h ports n x y) :
    Realizes f h ports n (Shear.shift x) (outputShift f h y) := by
  rw [realizes_iff f h ports hh hf hn] at r ⊢
  rw [commute f h a,r]

def diagram (a : ∀ i, deriv (f i) (h i 0) ≠ 0) :=
  filtration _ _ (commute f h (a false))

theorem fails_reflection (a : ∀ i, deriv (f i) (h i 0) ≠ 0) :
    let p := diagram f h a
    let A := response f h ports
    ¬ ReflectsDepth p.tail.transport p.allRows.transport (later A left right).transport
      (Module.finrank ℂ (Defect (joint A left) (right.comp (LinearMap.ker left).subtype))) := by
  intro p A
  rw [← p.section_iff]
  exact nonsplit _ _ (commute f h (a false)) (faithful f h a)

open EMLCircuit.SharedCorrection

/-- The two one-gate circuits realize the nonsplit extension on their
independent input slots, pinning first one increment and then both. -/
theorem calibrated :
    (∀ i, deriv (F i) (flat 0) ≠ 0) ∧
    ∀ n : ℕ, 0 < n → ∀ x y, Realizes F (fun _ => flat) ports n x y →
      Realizes F (fun _ => flat) ports n (Shear.shift x) (outputShift F (fun _ => flat) y) := by
  have a (i : Bool) : deriv (F i) (flat 0) ≠ 0 := by
    cases i <;> simp [flat,slopes.1,slopes.2,Complex.exp_ne_zero]
  exact ⟨a,fun _ hn => change_signal F (fun _ => flat) (fun _ => analyticAt_const)
    (EMLCircuit.bank_analytic circuits one _ safe_one) (a false) hn⟩

end Incidence.GermCorrection.SignalExtension
