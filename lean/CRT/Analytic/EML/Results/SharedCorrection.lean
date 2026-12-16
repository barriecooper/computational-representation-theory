module

public import CRT.Analytic.EML.JetRepair
public import CRT.Analytic.EML.Exhaustion
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # One shared coordinate for the two orientations of a principal gate -/

@[expose] public section
noncomputable section
namespace Incidence.EMLCircuit.SharedCorrection
open Complex GermCorrection

/-- False places the input on the exponential port. -/
def table (b : Bool) : EMLTable 1 where
  operand _ i := .inl (if b then 1-i else i)
  earlier g i := by
    change (if _ then _ else _ : Fin 2).val < g.val + 2
    omega
  output := .inr 0

def circuits (b : Bool) := (table b).realize

def one (_ : Bool) (_ : Unit) : ℂ := 1

def F := bank circuits one

theorem values (x : ℂ) : F false x = exp x ∧ F true x = exp 1 - log x := by
  have a (b : Bool) : (circuits b).value (one b) (.inl 0) x = x :=
    (circuits b).value_input (a := ()) rfl
  have c (b : Bool) : (circuits b).value (one b) (.inl 1) x = 1 :=
    (circuits b).value_scalar (a := ()) rfl
  have v (b : Bool) := (circuits b).value_gate (s := one b) (x := x)
    (v := (circuits b).output) (n := 2) rfl
  constructor
  · exact (v false).trans (show exp ((circuits false).value (one false) (.inl 0) x) -
      log ((circuits false).value (one false) (.inl 1) x) = exp x by rw [a,c,log_one,sub_zero])
  · exact (v true).trans (show exp ((circuits true).value (one true) (.inl 1) x) -
      log ((circuits true).value (one true) (.inl 0) x) = _ by rw [a,c])

theorem safe_one (b : Bool) : (circuits b).safe (one b) (circuits b).output 1 := by
  have a (i : Fin 2) : (circuits b).safe (one b) (.inl i) 1 := by
    rw [safe]
    fin_cases i <;> exact True.intro
  have c (i : Fin 2) : (circuits b).value (one b) (.inl i) 1 = 1 := by
    fin_cases i
    · exact (circuits b).value_input (a := ()) rfl
    · exact (circuits b).value_scalar (a := ()) rfl
  rw [(circuits b).safe_gate (n := 2) rfl]
  exact ⟨a _,a _,by
    change (circuits b).value (one b) (.inl (if b then 1-1 else 1)) 1 ∈ slitPlane
    rw [c]
    exact one_mem_slitPlane⟩

theorem slopes : deriv (F false) 1 = exp 1 ∧ deriv (F true) 1 = -1 := by
  rw [show F false = exp from funext fun x => (values x).1,
    show F true = fun x => exp 1 - log x from funext fun x => (values x).2]
  exact ⟨(hasDerivAt_exp _).deriv,by
    simpa using ((Complex.hasDerivAt_log one_mem_slitPlane).const_sub (exp 1)).deriv⟩

def flat (_ : ℂ) : ℂ := 1

def Joint (n : ℕ) (u v : ℂ) :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ (∀ k < n, coeff g k = coeff flat k) ∧
    ∀ b : Bool, coeff (F b ∘ g) n - coeff (F b ∘ flat) n = if b then v else u

theorem line {n : ℕ} (hn : 0 < n) (u v : ℂ) :
    Joint n u v ↔ u = -(exp 1 * v) := by
  unfold Joint F
  rw [shared circuits one flat analyticAt_const safe_one hn]
  change (∃ a : ℂ, ∀ b : Bool, deriv (F b) 1 * a = if b then v else u) ↔ _
  constructor
  · rintro ⟨a,e⟩
    have p : deriv (F false) 1 * a = u := e false
    have q : deriv (F true) 1 * a = v := e true
    rw [slopes.1] at p
    rw [slopes.2] at q
    rw [← p,← q]
    ring
  · intro h
    refine ⟨-v,fun b => ?_⟩
    cases b <;> simp [slopes.1,slopes.2,h]

theorem calibration :
    (∃ g : Bool → ℂ → ℂ, ∀ b, AnalyticAt ℂ (g b) 0 ∧
      (∀ k < 2, coeff (g b) k = coeff flat k) ∧
      coeff (F b ∘ g b) 2 - coeff (F b ∘ flat) 2 = if b then 0 else exp 1) ∧
    ¬ Joint 2 (exp 1) 0 ∧ Joint 2 (exp 1) (-1) := by
  refine ⟨?_,by simp [line (by decide : 0 < 2),exp_ne_zero],
    by simp [line (by decide : 0 < 2)]⟩
  let v : Bool → ℂ := fun b => if b then 0 else 1
  have a : AnalyticAt ℂ flat 0 := analyticAt_const
  refine ⟨fun b => shift flat 2 (v b),fun b => ?_⟩
  have low : ∀ k < 2, coeff (shift flat 2 (v b)) k = coeff flat k := fun k hk =>
    sub_eq_zero.mp ((shift_coeff a 2 _ k hk.le).trans (ite_eq_right hk.ne))
  have hf : AnalyticAt ℂ (F b) (flat 0) := (circuits b).analyticAt_value _ (safe_one b)
  refine ⟨shift_analytic a _ _,low,?_⟩
  rw [triangular (shift_analytic a 2 (v b)) a hf (by decide : 0 < 2) low 2 le_rfl,
    shift_coeff a 2 _ 2 le_rfl,ite_eq_left rfl,ite_eq_left rfl]
  cases b <;> simp [v,flat,slopes.1]

end Incidence.EMLCircuit.SharedCorrection
