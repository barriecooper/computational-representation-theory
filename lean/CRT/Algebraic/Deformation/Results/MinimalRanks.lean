module

public import CRT.Algebraic.Deformation.AffineTransport
public import CRT.Algebraic.Deformation.Degree
public import CRT.Algebraic.Deformation.Results.Minimal
public import CRT.Algebraic.Deformation.ReadoutMix

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open scoped BigOperators

private noncomputable abbrev x : Polynomials 2 := X 0
private noncomputable abbrev y : Polynomials 2 := X 1

private def weight (mixed : Bool) : ℂ := if mixed then 1 else 0

private noncomputable def early (mixed : Bool) : Polynomials 2 := x * (x + weight mixed • y)

/-- The same block with its earlier and later registers as the two readouts. -/
noncomputable def registerWitness (mixed : Bool) : TupleProgram 2 2 (Fin 2) :=
  ⟨(binaryWitness mixed).program, ![registerForm 1, registerForm 0]⟩

private def addSecond (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![1, c], ![0, 1]]

private theorem addSecond_inverse (c : ℂ) : addSecond c * addSecond (-c) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [addSecond]

private theorem registerWitness_eq_mix (mixed : Bool) :
    registerWitness mixed = mixReadouts (binaryWitness mixed) (addSecond (weight mixed)) := by
  have he : (registerWitness mixed).readout =
      (mixReadouts (binaryWitness mixed) (addSecond (weight mixed))).readout := by
    funext i
    change (registerWitness mixed).readout i = mix (addSecond (weight mixed)) (binaryWitness mixed).readout i
    rw [mix_apply, Fin.sum_univ_two]
    cases mixed <;> fin_cases i <;>
      simp [registerWitness, binaryWitness, addSecond, weight]
  cases mixed <;> exact congrArg (TupleProgram.mk _ ) he

private theorem first_register (mixed : Bool) : (firstGate mixed).registers 0 = early mixed := by
  cases mixed <;> simp [firstGate, Program.registers, early, weight]

private theorem both_registers (mixed : Bool) :
    (registerWitness mixed).program.registers = ![x * y, early mixed] := by
  funext j
  fin_cases j
  · simp [registerWitness, binaryWitness, Program.registers]
  · exact first_register mixed

private theorem newest_variation (mixed : Bool) (d : StageForms 2 2 ℂ) :
    registerDerivative (registerWitness mixed).program d 0 =
      AffineForm.eval (d (Fin.last 1)).1 (firstGate mixed).registers * y +
      AffineForm.eval (d (Fin.last 1)).2 (firstGate mixed).registers * x := by
  change registerDerivative ((firstGate mixed).push _ _) d 0 = _
  rw [registerDerivative_push, Fin.cons_zero]
  simp

private theorem earlier_variation (mixed : Bool) (d : StageForms 2 2 ℂ) :
    registerDerivative (registerWitness mixed).program d 1 =
      AffineForm.eval (d.prefix 0).1 Program.empty.registers * (x + weight mixed • y) +
      AffineForm.eval (d.prefix 0).2 Program.empty.registers * x := by
  change registerDerivative ((firstGate mixed).push _ _) d (Fin.succ (0 : Fin 1)) = _
  rw [registerDerivative_push, Fin.cons_succ]
  cases mixed <;> simp [firstGate, firstRegisterDerivative, weight]

private theorem evalThree (f : AffineForm 2 0) :
    f.eval Program.empty.registers = C (f 0) + C (f 1) * x + C (f 2) * y := by
  simp [AffineForm.eval, basis, Fin.addCases, Fin.sum_univ_succ, smul_eq_C_mul]
  ring

private theorem evalFour (f : AffineForm 2 1) (mixed : Bool) :
    f.eval (firstGate mixed).registers =
      C (f 0) + C (f 1) * x + C (f 2) * y + C (f 3) * early mixed := by
  simp [AffineForm.eval, basis, Fin.addCases, Fin.sum_univ_succ, first_register, smul_eq_C_mul]
  ring

private theorem evalFive (f : AffineForm 2 2) (mixed : Bool) :
    f.eval (registerWitness mixed).program.registers =
      C (f 0) + C (f 1) * x + C (f 2) * y + C (f 4) * early mixed + C (f 3) * (x * y) := by
  simp [AffineForm.eval, basis, Fin.addCases, Fin.sum_univ_succ, both_registers, smul_eq_C_mul]
  ring

private theorem registerWitness_J_earlier (mixed : Bool) (d : Direction 2 2 (Fin 2)) :
    J (registerWitness mixed) d 0 =
      (d.2 0).eval (registerWitness mixed).program.registers +
      (AffineForm.eval (d.1.prefix 0).1 Program.empty.registers * (x + weight mixed • y) +
        AffineForm.eval (d.1.prefix 0).2 Program.empty.registers * x) := by
  rw [J_apply]
  change formVariation (registerForm 1) _ _ _ = _
  rw [formVariation_register, earlier_variation]

private theorem registerWitness_J_newest (mixed : Bool) (d : Direction 2 2 (Fin 2)) :
    J (registerWitness mixed) d 1 =
      (d.2 1).eval (registerWitness mixed).program.registers +
      (AffineForm.eval (d.1 (Fin.last 1)).1 (firstGate mixed).registers * y +
        AffineForm.eval (d.1 (Fin.last 1)).2 (firstGate mixed).registers * x) := by
  rw [J_apply]
  change formVariation (registerForm 0) _ _ _ = _
  rw [formVariation_register, newest_variation]

private noncomputable def common (mixed : Bool) (a : Fin 5 → ℂ) : Polynomials 2 :=
  C (a 0) + C (a 1) * x + C (a 2) * y + C (a 3) * early mixed + C (a 4) * (x * y)

private noncomputable def firstImage (mixed : Bool) (a : Fin 5 → ℂ) (u : ℂ) : Polynomials 2 :=
  common mixed a + C u * (weight mixed • (y * y))

private noncomputable def secondImage (mixed : Bool) (b : Fin 8 → ℂ) : Polynomials 2 :=
  common mixed (fun i => b (Fin.castLE (by decide) i)) +
    C (b 5) * (y * y) + C (b 6) * (early mixed * x) + C (b 7) * (early mixed * y)

private theorem registerWitness_image (mixed : Bool) (v : Fin 2 → Polynomials 2) :
    v ∈ LinearMap.range (J (registerWitness mixed)) ↔
      ∃ a u b, firstImage mixed a u = v 0 ∧ secondImage mixed b = v 1 := by
  constructor
  · rintro ⟨d, rfl⟩
    let l := (d.1.prefix 0).1
    let h := (d.1.prefix 0).2
    let L := (d.1 (Fin.last 1)).1
    let H := (d.1 (Fin.last 1)).2
    let f := d.2 0
    let g := d.2 1
    let e := weight mixed
    refine ⟨![f 0, f 1 + l 0 + h 0, f 2 + e * l 0, f 4 + l 1 + h 1,
        f 3 + l 2 + h 2 - e * h 1], l 2,
      ![g 0, g 1 + H 0, g 2 + L 0, g 4 + H 1, g 3 + L 1 + H 2 - e * H 1,
        L 2, H 3, L 3], ?_, ?_⟩
    · rw [registerWitness_J_earlier, evalFive, evalThree, evalThree]
      simp [firstImage, common, early, smul_eq_C_mul, l, h, f, e]
      ring
    · rw [registerWitness_J_newest, evalFive, evalFour, evalFour]
      simp [secondImage, common, early, smul_eq_C_mul, L, H, g, e, Fin.castLE]
      ring
  · rintro ⟨a, u, b, ha, hb⟩
    let d : Direction 2 2 (Fin 2) :=
      ⟨Fin.lastCases (![0, 0, b 5, b 7], ![0, 0, 0, b 6]) (stageDirection ![0, 0, u] 0),
        ![![a 0, a 1, a 2, a 4 - u, a 3], ![b 0, b 1, b 2, b 4, b 3]]⟩
    have hprefix : d.1.prefix = stageDirection ![0, 0, u] 0 := by
      funext i
      simp [d, StageForms.prefix]
    have hlast : d.1 (Fin.last 1) = (![0, 0, b 5, b 7], ![0, 0, 0, b 6]) := by
      change Fin.lastCases (motive := fun i : Fin 2 => AffineForm 2 i.val × AffineForm 2 i.val)
        (![0, 0, b 5, b 7], ![0, 0, 0, b 6]) (stageDirection ![0, 0, u] 0) (Fin.last 1) = _
      rw [Fin.lastCases_last]
    refine ⟨d, funext fun i => ?_⟩
    fin_cases i
    · change J (registerWitness mixed) d 0 = v 0
      rw [← ha, registerWitness_J_earlier, evalFive, hprefix, stageDirection_zero, evalThree, eval_zero_form]
      simp [d, firstImage, common, smul_eq_C_mul]
      ring
    · change J (registerWitness mixed) d 1 = v 1
      rw [← hb, registerWitness_J_newest, evalFive, hlast, evalFour, evalFour]
      simp [d, secondImage, common, Fin.castLE]
      ring

private noncomputable def firstFalse : (Fin 5 → ℂ) →ₗ[ℂ] Polynomials 2 :=
  Fintype.linearCombination ℂ ![1, x, y, early false, x * y]

private noncomputable def firstTrue : (Fin 6 → ℂ) →ₗ[ℂ] Polynomials 2 :=
  Fintype.linearCombination ℂ ![1, x, y, early true, x * y, y * y]

private noncomputable def second (mixed : Bool) : (Fin 8 → ℂ) →ₗ[ℂ] Polynomials 2 :=
  Fintype.linearCombination ℂ ![1, x, y, early mixed, x * y, y * y, early mixed * x, early mixed * y]

private theorem firstFalse_apply (a : Fin 5 → ℂ) (u : ℂ) :
    firstFalse a = firstImage false a u := by
  simp [firstFalse, Fintype.linearCombination_apply, Fin.sum_univ_succ, smul_eq_C_mul,
    firstImage, common, weight]
  ring

private theorem firstTrue_apply (a : Fin 6 → ℂ) :
    firstTrue a = firstImage true (fun i => a i.castSucc) (a (Fin.last 5)) := by
  simp [firstTrue, Fintype.linearCombination_apply, Fin.sum_univ_succ, smul_eq_C_mul,
    firstImage, common, weight, Fin.castSucc, Fin.last]
  ring

private theorem second_apply (mixed : Bool) (b : Fin 8 → ℂ) :
    second mixed b = secondImage mixed b := by
  simp [second, Fintype.linearCombination_apply, Fin.sum_univ_succ, smul_eq_C_mul,
    secondImage, common, Fin.castLE]
  ring

private noncomputable def exps (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private noncomputable def mon (a b : ℕ) : Polynomials 2 := monomial (exps a b) 1

private theorem mon_x : mon 1 0 = x := by simp [mon, exps, MvPolynomial.X]
private theorem mon_y : mon 0 1 = y := by simp [mon, exps, MvPolynomial.X]

private theorem mon_mul (a b c d : ℕ) : mon a b * mon c d = mon (a + c) (b + d) := by
  simp only [mon, monomial_mul_monomial, mul_one]
  congr 1
  simp only [exps, Finsupp.single_add, add_add_add_comm]

private theorem coeff_C_mon (z : ℂ) (a b c d : ℕ) :
    lcoeff ℂ (exps c d) (C z * mon a b) = if a = c ∧ b = d then z else 0 := by
  change (C z * mon a b).coeff (exps c d) = _
  rw [mon, C_mul_monomial, mul_one, coeff_monomial]
  congr 1
  apply propext
  constructor
  · intro he
    have h0 := congrArg (fun v : Fin 2 →₀ ℕ => v 0) he
    have h1 := congrArg (fun v : Fin 2 →₀ ℕ => v 1) he
    exact ⟨by simpa [exps] using h0, by simpa [exps] using h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem coeff_C_value (z : ℂ) (a b : ℕ) :
    lcoeff ℂ (exps a b) (C z) = if 0 = a ∧ 0 = b then z else 0 := by
  have h : mon 0 0 = 1 := by simp [mon, exps]
  simpa only [h, mul_one] using coeff_C_mon z 0 0 a b

private theorem firstFalse_injective : Function.Injective firstFalse := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro a ha
  rw [LinearMap.mem_ker, firstFalse_apply a 0] at ha
  have hz (s t : ℕ) := congrArg (lcoeff (R := ℂ) (exps s t)) ha
  have h0 := hz 0 0
  have h1 := hz 1 0
  have h2 := hz 0 1
  have h3 := hz 2 0
  have h4 := hz 1 1
  simp only [firstImage, common, early, weight, Bool.false_eq_true, ite_false, zero_smul,
    add_zero, mul_zero, ← mon_x, ← mon_y, mon_mul, map_add,
    coeff_C_mon, coeff_C_value, map_zero] at h0 h1 h2 h3 h4
  norm_num at h0 h1 h2 h3 h4
  funext i
  fin_cases i <;> assumption

private theorem firstTrue_injective : Function.Injective firstTrue := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro a ha
  rw [LinearMap.mem_ker, firstTrue_apply] at ha
  have hz (s t : ℕ) := congrArg (lcoeff (R := ℂ) (exps s t)) ha
  have h0 := hz 0 0
  have h1 := hz 1 0
  have h2 := hz 0 1
  have h3 := hz 2 0
  have h4 := hz 1 1
  have h5 := hz 0 2
  simp only [firstImage, common, early, weight, ite_true, one_smul, ← mon_x, ← mon_y,
    mul_add, mon_mul, map_add, coeff_C_mon, coeff_C_value, map_zero,
    Fin.castSucc, Fin.last] at h0 h1 h2 h3 h4 h5
  norm_num at h0 h1 h2 h3 h4 h5
  have h4' : a 4 = 0 := by simpa [show a 3 = 0 from h3] using h4
  funext i
  fin_cases i <;> assumption

private theorem second_injective (mixed : Bool) : Function.Injective (second mixed) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro b hb
  rw [LinearMap.mem_ker, second_apply] at hb
  have hz (s t : ℕ) := congrArg (lcoeff (R := ℂ) (exps s t)) hb
  have h0 := hz 0 0
  have h1 := hz 1 0
  have h2 := hz 0 1
  have h3 := hz 2 0
  have h4 := hz 1 1
  have h5 := hz 0 2
  have h6 := hz 3 0
  have h7 := hz 2 1
  cases mixed <;>
    simp only [secondImage, common, early, weight, Bool.false_eq_true, ite_false, ite_true,
      zero_smul, one_smul, add_zero, ← mon_x, ← mon_y, mul_add, add_mul, mon_mul,
      map_add, coeff_C_mon, coeff_C_value, map_zero, Fin.castLE] at h0 h1 h2 h3 h4 h5 h6 h7 <;>
    norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  · funext i
    fin_cases i <;> assumption
  · have h4' : b 4 = 0 := by simpa [show b 3 = 0 from h3] using h4
    have h7' : b 7 = 0 := by simpa [show b 6 = 0 from h6] using h7
    funext i
    fin_cases i <;> assumption

private noncomputable def firstRange (mixed : Bool) : Submodule ℂ (Polynomials 2) :=
  if mixed then LinearMap.range firstTrue else LinearMap.range firstFalse

private theorem firstRange_iff (mixed : Bool) (v : Polynomials 2) :
    v ∈ firstRange mixed ↔ ∃ a u, firstImage mixed a u = v := by
  cases mixed
  · change (∃ a, firstFalse a = v) ↔ _
    exact ⟨fun ⟨a, h⟩ => ⟨a, 0, (firstFalse_apply a 0).symm.trans h⟩,
      fun ⟨a, u, h⟩ => ⟨a, (firstFalse_apply a u).trans h⟩⟩
  · change (∃ a, firstTrue a = v) ↔ _
    constructor
    · rintro ⟨a, h⟩
      exact ⟨_, _, (firstTrue_apply a).symm.trans h⟩
    · rintro ⟨a, u, h⟩
      refine ⟨Fin.snoc a u, ?_⟩
      rw [firstTrue_apply, Fin.snoc_last]
      simpa using h

private theorem registerWitness_range_map (mixed : Bool) :
    (LinearMap.range (J (registerWitness mixed))).map
      (LinearEquiv.finTwoArrow ℂ (Polynomials 2)).toLinearMap =
        (firstRange mixed).prod (LinearMap.range (second mixed)) := by
  ext w
  rw [Submodule.mem_map_equiv, registerWitness_image, Submodule.mem_prod, firstRange_iff,
    LinearMap.mem_range]
  change (∃ a u b, firstImage mixed a u = w.1 ∧ secondImage mixed b = w.2) ↔ _
  simp only [second_apply]
  exact ⟨fun ⟨a, u, b, h, k⟩ => ⟨⟨a, u, h⟩, ⟨b, k⟩⟩,
    fun ⟨⟨a, u, h⟩, ⟨b, k⟩⟩ => ⟨a, u, b, h, k⟩⟩

private theorem registerWitness_rank (mixed : Bool) :
    Module.finrank ℂ (LinearMap.range (J (registerWitness mixed))) =
      if mixed then 14 else 13 := by
  rw [← (LinearEquiv.finTwoArrow ℂ (Polynomials 2)).finrank_map_eq, registerWitness_range_map,
    ((firstRange mixed).prodEquiv (LinearMap.range (second mixed))).finrank_eq]
  have hs := LinearMap.finrank_range_of_inj (second_injective mixed)
  cases mixed
  · change Module.finrank ℂ (LinearMap.range firstFalse × LinearMap.range (second false)) = 13
    rw [Module.finrank_prod, LinearMap.finrank_range_of_inj firstFalse_injective, hs]
    simp
  · change Module.finrank ℂ (LinearMap.range firstTrue × LinearMap.range (second true)) = 14
    rw [Module.finrank_prod, LinearMap.finrank_range_of_inj firstTrue_injective, hs]
    simp

theorem binaryWitness_rank (mixed : Bool) :
    Module.finrank ℂ (LinearMap.range (J (binaryWitness mixed))) = if mixed then 14 else 13 := by
  let A := addSecond (weight mixed)
  let B := addSecond (-weight mixed)
  have hAB : A * B = 1 := addSecond_inverse _
  have hBA : B * A = 1 := by simpa [A, B] using addSecond_inverse (-weight mixed)
  let F : (Fin 2 → Polynomials 2) ≃ₗ[ℂ] (Fin 2 → Polynomials 2) := mixEquiv A B hBA hAB
  rw [← F.finrank_map_eq (LinearMap.range (J (binaryWitness mixed)))]
  change Module.finrank ℂ ((LinearMap.range (J (binaryWitness mixed))).map
    (mixEquiv A B hBA hAB).toLinearMap) = _
  rw [mixRange_map, ← registerWitness_eq_mix mixed, registerWitness_rank]

theorem binaryDirection_finrank : Module.finrank ℂ (Direction 2 2 (Fin 2)) = 24 := by
  simp [Direction, StageForms, Module.finrank_prod, Module.finrank_pi_fintype, Fin.sum_univ_two]

theorem binaryWitness_kernel_finrank (mixed : Bool) :
    Module.finrank ℂ (LinearMap.ker (J (binaryWitness mixed))) = if mixed then 10 else 11 := by
  have h := (J (binaryWitness mixed)).finrank_range_add_finrank_ker
  rw [binaryWitness_rank, binaryDirection_finrank] at h
  cases mixed <;> simp_all <;> omega

theorem binaryWitness_kernels_not_equivalent :
    IsEmpty (LinearMap.ker (J (binaryWitness false)) ≃ₗ[ℂ] LinearMap.ker (J (binaryWitness true))) := by
  refine ⟨fun e => ?_⟩
  have he := e.finrank_eq
  rw [binaryWitness_kernel_finrank false, binaryWitness_kernel_finrank true] at he
  simp at he

private abbrev DegreeFourExponents :=
  {m : (Fin 2 →₀ ℕ) | (m.sum fun _ e => e) ≤ 4}

private abbrev DegreeFourPairs :=
  {p : Fin 5 × Fin 5 // p.1.val + p.2.val ≤ 4}

private theorem sum_exps (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

private noncomputable def degreeFourEquiv : DegreeFourExponents ≃ DegreeFourPairs where
  toFun m :=
    have h : m.val 0 + m.val 1 ≤ 4 := (sum_exps m.val) ▸ m.property
    ⟨(⟨m.val 0, by omega⟩, ⟨m.val 1, by omega⟩), h⟩
  invFun p := ⟨exps p.val.1 p.val.2, by
    change (exps p.val.1 p.val.2).sum (fun _ e => e) ≤ 4
    rw [sum_exps]
    simpa [exps] using p.property⟩
  left_inv m := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [exps]
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> simp [exps]

theorem degreeFour_polynomial_finrank : Module.finrank ℂ (restrictTotalDegree (Fin 2) ℂ 4) = 15 := by
  let : Fintype DegreeFourExponents := Fintype.ofEquiv DegreeFourPairs degreeFourEquiv.symm
  have h := Module.finrank_eq_card_basis
    (basisRestrictSupport (R := ℂ) {m : (Fin 2 →₀ ℕ) | (m.sum fun _ e => e) ≤ 4})
  change Module.finrank ℂ (restrictTotalDegree (Fin 2) ℂ 4) = Fintype.card DegreeFourExponents at h
  rw [h, Fintype.card_congr degreeFourEquiv]
  decide

theorem binaryWitness_bounded_target_finrank : Module.finrank ℂ (boundedOutputs 2 4 (Fin 2)) = 30 := by
  rw [(boundedOutputsEquiv 2 4 (Fin 2)).finrank_eq, Module.finrank_pi_fintype, Fin.sum_univ_two,
    degreeFour_polynomial_finrank]

theorem binaryWitness_bounded_cokernel_finrank (mixed : Bool) :
    Module.finrank ℂ ((boundedOutputs 2 4 (Fin 2)) ⧸ LinearMap.range (boundedJ (binaryWitness mixed))) =
      if mixed then 16 else 17 := by
  have h := (LinearMap.range (boundedJ (binaryWitness mixed))).finrank_quotient_add_finrank
  change _ + _ = Module.finrank ℂ (boundedOutputs 2 4 (Fin 2)) at h
  rw [boundedJ_range_finrank, binaryWitness_rank, binaryWitness_bounded_target_finrank] at h
  cases mixed <;> simp_all

/-- The mixed path specialized at a scalar, still with two actual products. -/
noncomputable def binaryParameterWitness (c : ℂ) : TupleProgram 2 2 (Fin 2) :=
  ⟨(Program.empty.push (inputForm 0 0 + c • inputForm 0 1)
      (inputForm 0 0 + inputForm 0 1)).push (inputForm 1 0) (inputForm 1 1),
    ![registerForm 1 - (1 + c) • registerForm 0, registerForm 0]⟩

private theorem eval_smul_form (c : ℂ) (f : AffineForm r n) (v : Fin n → Polynomials r) :
    (c • f).eval v = c • f.eval v := by
  simp [AffineForm.eval, smul_smul, Finset.smul_sum, Pi.smul_apply]

theorem binaryParameterWitness_output (c : ℂ) :
    (binaryParameterWitness c).output = ![X 0 * X 0 + C c * (X 1 * X 1), X 0 * X 1] := by
  funext i
  fin_cases i <;>
    simp [binaryParameterWitness, TupleProgram.output, Program.output, Program.registers, eval_smul_form,
      smul_eq_C_mul, map_add]; ring

theorem binaryParameterWitness_minimum (c : ℂ) (p : TupleProgram 2 t (Fin 2))
    (hp : p.output = (binaryParameterWitness c).output) : 2 ≤ t := by
  let L : Polynomials 2 →ₗ[ℂ] (Fin 2 → ℂ) := LinearMap.pi ![lcoeff ℂ (exps 2 0), lcoeff ℂ (exps 1 1)]
  have hL (f : Polynomials 2) (hf : f.totalDegree ≤ 2 ^ 0) : L f = 0 := by
    funext i
    fin_cases i <;> apply coeff_eq_zero_of_totalDegree_lt <;> apply hf.trans_lt <;>
      exact (show _ < Finsupp.sum _ (fun _ e => e) from by rw [sum_exps]; simp [exps])
  have hmon (a b c d : ℕ) :
      lcoeff ℂ (exps c d) (mon a b) = if a = c ∧ b = d then 1 else 0 := by
    simpa only [map_one, one_mul] using coeff_C_mon 1 a b c d
  have h (i : Fin 2) : L (p.output i) = Pi.basisFun ℂ (Fin 2) i := by
    rw [hp, binaryParameterWitness_output, Pi.basisFun_apply]
    funext j
    fin_cases i <;> fin_cases j
    · change lcoeff ℂ (exps 2 0) (x * x + C c * (y * y)) = 1
      rw [map_add, ← mon_x, ← mon_y, mon_mul, mon_mul, hmon, coeff_C_mon]
      norm_num
    · change lcoeff ℂ (exps 1 1) (x * x + C c * (y * y)) = 0
      rw [map_add, ← mon_x, ← mon_y, mon_mul, mon_mul, hmon, coeff_C_mon]
      norm_num
    · change lcoeff ℂ (exps 2 0) (x * y) = 0
      rw [← mon_x, ← mon_y, mon_mul, hmon]
      norm_num
    · change lcoeff ℂ (exps 1 1) (x * y) = 1
      rw [← mon_x, ← mon_y, mon_mul, hmon]
      norm_num
  have hi : LinearIndependent ℂ (fun i => L (p.output i)) := by
    simp_rw [h]
    exact (Pi.basisFun ℂ (Fin 2)).linearIndependent
  have hb := card_le_products_sub_prefix p L 0 hL hi
  simpa using hb

private def collapseY : AffineCoordinates 2 1 ℂ :=
  ⟨0, ![![1], ![0]]⟩

/-- Specializing y to zero kills this nonzero obstruction even though the
coefficient and output substitution square still commutes. -/
theorem binaryWitness_obstruction_killed_by_specialization :
    ∃ T : AffineCoordinates 2 1 ℂ,
      obstruction (binaryWitness false) binaryTarget ≠ 0 ∧
      T.pullObstruction (binaryWitness false) (obstruction (binaryWitness false) binaryTarget) = 0 := by
  refine ⟨collapseY, binaryWitness_obstructed, ?_⟩
  rw [AffineCoordinates.pullObstruction_apply]
  have h : collapseY.pullOutput binaryTarget = 0 := by
    funext i
    change collapseY.substitution (binaryTarget i) = 0
    fin_cases i <;>
      simp [binaryTarget, AffineCoordinates.substitution, AffineCoordinates.values,
        AffineCoordinates.map, collapseY]
  rw [h]
  exact map_zero _

end Incidence.ProductWitnessTangent
