module

public import CRT.Algebraic.Deformation.InputTranslation
public import CRT.Algebraic.Deformation.QuadraticSlice

/-! # The complete tangent fibre at every minimum witness for (x²,x⁴) -/

@[expose] public section

namespace Incidence.ProductWitnessTangent.FourthPower
open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
noncomputable section
variable (p : TupleProgram 1 2 (Fin 2)) (e : p.output = target)

include e in
theorem available (f : Polynomials 1) (deg : f.totalDegree ≤ 4)
    (hc : f.coeff (Finsupp.single 0 3) = 0) : f ∈ p.program.span := by
  have out (i) : target i ∈ p.program.span := (p.program.mem_span_iff _).mpr
    ⟨p.readout i,congrFun e i⟩
  rw [f.as_sum]
  apply Submodule.sum_mem
  intro m hm
  have eq : m = Finsupp.single 0 (m 0) := by
    apply DFunLike.ext; intro i
    rw [Subsingleton.elim i 0,Finsupp.single_eq_same]
  generalize hk : m 0 = k at eq
  subst m
  have l := (le_totalDegree hm).trans deg
  simp at l
  rw [← C_mul_X_pow_eq_monomial, C_mul']
  apply Submodule.smul_mem
  obtain rfl|rfl|rfl|rfl|rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  · rw [pow_zero]; exact p.program.one_mem
  · rw [pow_one]; exact p.program.input_mem _
  · exact out 0
  · exact (mem_support_iff.mp hm hc).elim
  exact out 1

def cubic (f : Polynomials 1) := f.coeff (Finsupp.single 0 3)

include e in
theorem shifted :
    cubic (J p (translation 0 p) 0) = 0 ∧ cubic (J p (translation 0 p) 1) = 4 := by
  refine ⟨no_cubic p e _,?_⟩
  rw [translate,e]
  change cubic (pderiv 0 ((X 0 : Polynomials 1)^4)) = 4
  rw [pderiv_pow,pderiv_X_self,mul_one]
  change cubic (4 * (X 0)^3) = 4
  rw [show (4 : Polynomials 1) = C 4 by exact (map_ofNat C 4).symm, C_mul']
  simp [cubic,coeff_X_pow]

include e in
/-- The obstruction is independent of all factor choices. The second
output can acquire an arbitrary cubic by translating the input. -/
theorem image (u : Fin 2 → Polynomials 1) :
    u ∈ (J p).range ↔ (∀ i, (u i).totalDegree ≤ 4) ∧ cubic (u 0) = 0 := by
  constructor
  · rintro ⟨d,rfl⟩
    exact ⟨J_degree_le p d,no_cubic p e d⟩
  rintro ⟨deg,zero⟩
  let a := cubic (u 1) / 4
  let v := J p (translation 0 p)
  have h : u - a • v ∈ (J p).range := by
    apply readout_mem
    intro i
    apply available p e
    · have hv : v ∈ boundedOutputs 1 4 (Fin 2) := J_degree_le p _
      exact ((boundedOutputs 1 4 (Fin 2)).sub_mem (show u ∈ boundedOutputs 1 4 (Fin 2) from deg)
        ((boundedOutputs 1 4 (Fin 2)).smul_mem a hv) : ∀ i, ((u - a • v) i).totalDegree ≤ 4) i
    change cubic (u i - a • v i) = 0
    have diff (x y : Polynomials 1) : cubic (x-a • y) = cubic x - a*cubic y := by
      simp [cubic]
    rw [diff]
    obtain ⟨h0,h1⟩ := shifted p e
    unfold v
    fin_cases i
    · simpa using (show cubic (u 0) - a*cubic (J p (translation 0 p) 0) = 0 by rw [zero,h0,mul_zero,sub_zero])
    change cubic (u 1) - a*cubic (J p (translation 0 p) 1) = 0
    rw [h1]
    unfold a
    ring
  have k : a • v ∈ (J p).range := Submodule.smul_mem _ _ ⟨_,rfl⟩
  simpa using (J p).range.add_mem h k

abbrev Box := boundedOutputs 1 4 (Fin 2)

def detector : Box →ₗ[ℂ] ℂ :=
  (lcoeff ℂ (Finsupp.single 0 3)).comp ((LinearMap.proj 0).comp Box.subtype)

include e in
theorem detected : detector.ker = (boundedJ p).range := by
  ext u
  rw [LinearMap.mem_ker]
  change cubic (u.val 0) = 0 ↔ _
  constructor
  · intro hc
    obtain ⟨d,h⟩ := (image p e u.val).mpr ⟨u.property,hc⟩
    exact ⟨d,Subtype.ext h⟩
  rintro ⟨d,rfl⟩
  exact no_cubic p e d

def obstructionLine (hp : p.output = target) :
    (Box ⧸ (boundedJ p).range) ≃ₗ[ℂ] ℂ := by
  rw [← detected p hp]
  apply LinearMap.quotKerEquivOfSurjective
  let u : Box := ⟨request,by intro i; fin_cases i <;> simp [request,totalDegree_X_pow]⟩
  have one : detector u = 1 := by
    change cubic (X 0 ^ 3) = 1
    simp [cubic,coeff_X_pow]
  exact fun c => ⟨c • u,by rw [map_smul,one,smul_eq_mul,mul_one]⟩

include e in
theorem batch_line {n : ℕ} {Z : Fin n → Fin 1 → ℂ}
    (hz : Function.Injective (sample 4 (Fin 2) Z)) :
    Module.finrank ℂ ((sample 4 (Fin 2) Z).range ⧸ (sampledTargetJ p Z).range) = 1 :=
  (sampled_cokernel p hz).trans ((obstructionLine p e).finrank_eq.trans (Module.finrank_self ℂ))

end
end Incidence.ProductWitnessTangent.FourthPower
