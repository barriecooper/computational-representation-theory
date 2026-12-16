module

public import CRT.Algebraic.Deformation.InputTranslation
public import CRT.Algebraic.Deformation.UnivariateTwo

/-! # Actual first jets of the univariate two-product compiler -/

@[expose] public section

namespace Incidence.ProductWitnessTangent.Univariate
open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
noncomputable section
variable {ι : Type}

abbrev newest := registerSlot (r := 1) (0 : Fin 2)

theorem top_entries (a b : ℂ) :
    entry ((block a b).registers 0) 3 = a ∧ entry ((block a b).registers 0) 4 = b := by
  have single (i j : ℕ) : Finsupp.single (0 : Fin 1) i = Finsupp.single 0 j ↔ i = j :=
    (Finsupp.single_injective 0).eq_iff
  simp [entry,top,coeff_X_pow,single]

theorem high_slot (p : Program 1 2) (f : AffineForm 1 2) (k : ℕ) (h : 2 < k) :
    entry (p.output f) k = f newest * entry (p.registers 0) k :=
  high_readout _ (high_power (n := 1) (0 : Fin 1) k h) p f

theorem high_change (p : TupleProgram 1 2 ι) (d : Direction 1 2 ι) (i : ι)
    (k : ℕ) (h : 2 < k) :
    entry (J p d i) k = d.2 i newest * entry (p.program.registers 0) k +
      p.readout i newest * entry (registerDerivative p.program d.1 0) k :=
  high_variation _ (high_power (n := 1) (0 : Fin 1) k h) p d i

theorem pinned (a b : ℂ) (f : Polynomials 1) (deg : f.totalDegree ≤ 4)
    (c : ℂ) (h : entry f 3 = c*a) (k : entry f 4 = c*b) :
    ∃ u, (block a b).output u = f ∧ u newest = c := by
  obtain ⟨u,rfl⟩ := ((block a b).mem_span_iff _).mp (synthesize a b f deg c h k)
  rw [high_slot _ _ 3 (by decide),(top_entries a b).1] at h
  rw [high_slot _ _ 4 (by decide),(top_entries a b).2] at k
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · subst a b
      refine ⟨u + (c-u newest) • registerForm 0,?_,?_⟩
      · have scaled (z : ℂ) (g : AffineForm 1 2) (v : Fin 2 → Polynomials 1) :
            (z • g).eval v = z • g.eval v := by
          simp [AffineForm.eval,smul_smul,Finset.smul_sum,Pi.smul_apply]
        simp [Program.output,scaled,top]
      simp [newest,registerForm,AffineForm.select]
    exact ⟨u,rfl,mul_right_cancel₀ hb k⟩
  exact ⟨u,rfl,mul_right_cancel₀ ha h⟩

def move (x y : ℂ) : StageForms 1 2 ℂ :=
  Fin.lastCases (0,x • inputForm 1 0 + y • registerForm 0) (fun _ => (0,0))

theorem moves_top (a b x y : ℂ) :
    registerDerivative (block a b) (move x y) 0 = (block x y).registers 0 := by
  have e : (move x y).prefix = 0 := by funext i; fin_cases i; rfl
  have last : move x y (Fin.last 1) = (0,x • inputForm 1 0 + y • registerForm 0) := rfl
  have zero (k : Fin (1+(1+1))) : tangentBasis (0 : Fin 1 → Polynomials 1) k = 0 := by
    fin_cases k <;> rfl
  unfold block
  rw [registerDerivative_push,e,last,map_zero]
  simp only [Fin.cons_zero,Program.registers,formVariation,zero,smul_zero,
    Finset.sum_const_zero,add_zero,eval_zero_form,zero_mul,zero_add,mul_comm]

/-- Values and velocities share one factorization of their high coefficient
columns. The low terms are freely adjustable by the readouts. -/
def Factors (u v : ι → Polynomials 1) :=
  ∃ a b x y : ℂ, ∃ c d : ι → ℂ, ∀ i,
    entry (u i) 3 = c i*a ∧ entry (u i) 4 = c i*b ∧
    entry (v i) 3 = d i*a + c i*x ∧ entry (v i) 4 = d i*b + c i*y

def Actual (u v : ι → Polynomials 1) :=
  ∃ p : TupleProgram 1 2 ι, p.output = u ∧ v ∈ (J p).range

theorem actual_iff (u v : ι → Polynomials 1) :
    Actual u v ↔ (∀ i, (u i).totalDegree ≤ 4) ∧ (∀ i, (v i).totalDegree ≤ 4) ∧ Factors u v := by
  constructor
  · rintro ⟨p,rfl,d,rfl⟩
    exact ⟨fun i => p.program.output_degree_le (p.readout i),J_degree_le p d,
      entry (p.program.registers 0) 3,entry (p.program.registers 0) 4,
      entry (registerDerivative p.program d.1 0) 3,entry (registerDerivative p.program d.1 0) 4,
      (fun i => p.readout i newest),(fun i => d.2 i newest),fun i =>
      ⟨high_slot p.program _ 3 (by decide),high_slot p.program _ 4 (by decide),
        high_change p d i 3 (by decide),high_change p d i 4 (by decide)⟩⟩
  rintro ⟨hu,hv,a,b,x,y,c,d,h⟩
  choose f hf cf using fun i => pinned a b _ (hu i) (c i) (h i).1 (h i).2.1
  let p : TupleProgram 1 2 ι := ⟨block a b,f⟩
  let w := J p (move x y,0)
  have topW (i k) (hk : 2 < k) :
      entry (w i) k = c i * entry ((block x y).registers 0) k := by
    unfold w
    rw [high_change p _ i k hk]
    simp [p,moves_top,cf]
  refine ⟨p,funext hf,?_⟩
  have rest : v-w ∈ (J p).range := by
    apply readout_mem
    intro i
    have deg : v-w ∈ boundedOutputs 1 4 ι :=
      (boundedOutputs 1 4 ι).sub_mem hv (show w ∈ boundedOutputs 1 4 ι from J_degree_le p _)
    apply synthesize a b _ ((show ∀ i, ((v-w) i).totalDegree ≤ 4 from deg) i) (d i)
    · rw [Pi.sub_apply,show entry (v i - w i) 3 = entry (v i) 3 - entry (w i) 3 by simp [entry],
        topW i _ (by decide),(top_entries x y).1,(h i).2.2.1,add_sub_cancel_right]
    rw [Pi.sub_apply,show entry (v i - w i) 4 = entry (v i) 4 - entry (w i) 4 by simp [entry],
      topW i _ (by decide),(top_entries x y).2,(h i).2.2.2,add_sub_cancel_right]
  have hw : w ∈ (J p).range := ⟨_,rfl⟩
  simpa using (J p).range.add_mem rest hw

end
end Incidence.ProductWitnessTangent.Univariate
