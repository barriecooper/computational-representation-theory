module

public import CRT.Algebraic.Deformation.Results.BatchWitness
public import CRT.Algebraic.Deformation.Results.SlotEnergy
import Mathlib.Tactic.Ring

/-! # A common tangent equation for every implementation at a product budget -/

@[expose] public section

namespace Incidence.ProductWitnessTangent
open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
noncomputable section

variable {r n : ℕ} {ι : Type}


def High (n : ℕ) (f : Polynomials r →ₗ[ℂ] ℂ) :=
  ∀ x, x.totalDegree ≤ 2^n → f x = 0

theorem high_basis (f : Polynomials r →ₗ[ℂ] ℂ) (hf : High n f)
    (v : Fin (n+1) → Polynomials r) (low : ∀ i : Fin n, (v i.succ).totalDegree ≤ 2^n)
    (i : Fin (1 + (r + (n+1)))) (ne : i ≠ (registerSlot (r := r) (0 : Fin (n+1)))) :
    f (basis v i) = 0 ∧ f (tangentBasis v i) = 0 := by
  have one : 1 ≤ 2^n := Nat.one_le_pow _ _ (by decide)
  revert ne
  refine Fin.addCases (fun _ _ => ?_) (Fin.addCases (fun j _ => ?_) (fun j => ?_)) i
  · simp [basis,tangentBasis,hf 1 (by simp)]
  · simp [basis,tangentBasis,hf (X j) (by simpa using one)]
  refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) j
  simp [basis,tangentBasis,hf _ (low j)]

theorem high_readout (f : Polynomials r →ₗ[ℂ] ℂ) (hf : High n f)
    (p : Program r (n+1)) (u : AffineForm r (n+1)) :
    f (p.output u) = u ((registerSlot (r := r) (0 : Fin (n+1)))) * f (p.registers 0) := by
  have low (i : Fin n) : (p.registers i.succ).totalDegree ≤ 2^n := by
    cases p with
    | push q l h => exact q.register_degree_le i
  rw [Program.output,AffineForm.eval,map_sum,Finset.sum_eq_single ((registerSlot (r := r) (0 : Fin (n+1))))]
  · simp [registerSlot,basis]
  · intro i _ ne
    rw [map_smul,(high_basis f hf _ low i ne).1,smul_zero]
  simp

theorem high_variation (f : Polynomials r →ₗ[ℂ] ℂ) (hf : High n f)
    (p : TupleProgram r (n+1) ι) (d : Direction r (n+1) ι) (i : ι) :
    f (J p d i) = d.2 i ((registerSlot (r := r) (0 : Fin (n+1)))) * f (p.program.registers 0) +
      p.readout i ((registerSlot (r := r) (0 : Fin (n+1)))) * f (registerDerivative p.program d.1 0) := by
  have low (j : Fin n) : (registerDerivative p.program d.1 j.succ).totalDegree ≤ 2^n := by
    cases p.program with
    | push q l h =>
      rw [registerDerivative_push]
      exact registerDerivative_degree_le q d.1.prefix j
  rw [J_apply,formVariation,map_add,map_sum,Finset.sum_eq_single ((registerSlot (r := r) (0 : Fin (n+1))))]
  · refine congrArg₂ (· + ·) (high_readout f hf p.program (d.2 i)) ?_
    simp [registerSlot,tangentBasis]
  · intro j _ ne
    rw [map_smul,(high_basis f hf _ low j ne).2,smul_zero]
  simp

/-- At the last stage every high observable sees the same single
register. Differentiating its rank-one factorization kills each minor. -/
theorem tangent_minor (f g : Polynomials r →ₗ[ℂ] ℂ) (hf : High n f) (hg : High n g)
    (p : TupleProgram r (n+1) ι) (d : Direction r (n+1) ι) (i j : ι) :
    f (J p d i) * g (p.output j) + f (p.output i) * g (J p d j) =
    g (J p d i) * f (p.output j) + g (p.output i) * f (J p d j) := by
  simp only [high_variation f hf,high_variation g hg,TupleProgram.output,
    high_readout f hf,high_readout g hg]
  ring

theorem high_power (j : Fin r) (k : ℕ) (hk : 2^n < k) :
    High n (lcoeff ℂ (Finsupp.single j k) : Polynomials r →ₗ[ℂ] ℂ) := by
  intro x hx
  change x.coeff _ = 0
  by_contra h
  have e := (le_totalDegree (mem_support_iff.mpr h)).trans hx
  simp at e
  omega

namespace FourthPower

def target : Fin 2 → Polynomials 1 := ![X 0 ^ 2, X 0 ^ 4]
def request : Fin 2 → Polynomials 1 := ![X 0 ^ 3, 0]

def two : TupleProgram 1 2 (Fin 2) :=
  ⟨(Program.empty.push (inputForm 0 0) (inputForm 0 0)).push (registerForm 0) (registerForm 0),
    ![registerForm 1,registerForm 0]⟩

theorem realized_two : two.output = target := by
  funext i
  fin_cases i <;> simp [two,TupleProgram.output,Program.output,Program.registers,target] <;> ring

theorem minimum {t : ℕ} (p : TupleProgram 1 t (Fin 2)) (e : p.output = target) : 2 ≤ t := by
  have h := p.program.output_degree_le (p.readout 1)
  change (p.output 1).totalDegree ≤ _ at h
  rw [e] at h
  simp [target,totalDegree_X_pow] at h
  by_contra! lt
  obtain rfl|rfl : t = 0 ∨ t = 1 := by omega
  all_goals contradiction

theorem no_cubic (p : TupleProgram 1 2 (Fin 2)) (e : p.output = target)
    (d : Direction 1 2 (Fin 2)) :
    (J p d 0).coeff (Finsupp.single 0 3) = 0 := by
  have h := tangent_minor _ _ (high_power (n := 1) (0 : Fin 1) 3 (by decide))
    (high_power 0 4 (by decide)) p d 0 1
  rw [e] at h
  have diff (a b : ℕ) (ne : a ≠ b) :
      Finsupp.single (0 : Fin 1) a ≠ Finsupp.single 0 b :=
    fun eq => ne (by simpa using DFunLike.congr_fun eq 0)
  simp only [target,Matrix.cons_val_zero,Matrix.cons_val_one,lcoeff_apply,coeff_X_pow] at h
  simpa [diff 2 3 (by decide),diff 4 3 (by decide),diff 2 4 (by decide)] using h

def three : TupleProgram 1 3 (Fin 2) :=
  ⟨two.program.push (inputForm 2 0) (registerForm 1),![registerForm 2,registerForm 1]⟩

def changeReadout : Direction 1 3 (Fin 2) := (0,![registerForm 0,0])

theorem realized_three : three.output = target ∧ J three changeReadout = request := by
  constructor
  · funext i
    fin_cases i <;> simp [three,two,TupleProgram.output,Program.output,Program.registers,target,
      show ∀ (a : Polynomials 1) (v : Fin 2 → Polynomials 1), Fin.cons (α := fun _ => Polynomials 1) a v (2 : Fin 3) = v 1 from fun _ _ => rfl] <;> ring
  funext i
  rw [J_apply]
  change formVariation _ _ _ (registerDerivative three.program 0) = _
  rw [map_zero]
  fin_cases i
  · simp [three,two,changeReadout,request,Program.registers]
    ring
  simp [three,changeReadout,request,show ∀ v : Fin 3 → Polynomials 1, (0 : AffineForm 1 3).eval v = 0 by simp [AffineForm.eval]]

theorem tangent_minimum :
    IsLeast {t | ∃ p : TupleProgram 1 t (Fin 2), p.output = target ∧ request ∈ (J p).range} 3 := by
  refine ⟨⟨three,realized_three.1,changeReadout,realized_three.2⟩,?_⟩
  rintro t ⟨p,e,d,h⟩
  have lo := minimum p e
  by_contra! lt
  have eq : t = 2 := by omega
  subst t
  have k := no_cubic p e d
  rw [h] at k
  simp [request,coeff_X_pow] at k

end FourthPower
end
end Incidence.ProductWitnessTangent
