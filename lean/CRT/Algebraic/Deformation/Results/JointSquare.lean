module

public import CRT.Algebraic.Deformation.RelativeObstruction
public import CRT.Algebraic.Deformation.Lifting.Ranked
public import CRT.Algebraic.Deformation.Degree
public import CRT.Algebraic.Deformation.Results.SquareReplay
public import CRT.Algebraic.Deformation.Results.SquareDirections

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open ProductWitnessQuiver

private theorem eval_square_empty (f : AffineForm 1 0) :
    f.eval (Program.empty : Program 1 0).registers = C (f 0) + C (f 1) * X 0 := by
  rw [eval_square_slots]
  simp

private theorem eval_square_one (f : AffineForm 1 1) :
    f.eval firstSquare.registers = C (f 0) + C (f 1) * X 0 + C (f 2) * X 0 ^ 2 := by
  rw [eval_square_slots, Fin.sum_univ_one, firstSquare_register]
  rfl

/-- All marked directions of the one-square witness have exactly these
three possible polynomial coefficients. -/
theorem square_J_coordinates (d : Direction 1 1 Unit) :
    J squareTarget d () =
      C (d.2 () 0) +
        C (d.2 () 1 + (d.1 0).1 0 + (d.1 0).2 0) * X 0 +
        C (d.2 () 2 + (d.1 0).1 1 + (d.1 0).2 1) * X 0 ^ 2 := by
  rw [J_apply]
  change formVariation (registerForm 0) (d.2 ()) firstSquare.registers
    (registerDerivative firstSquare d.1) = _
  rw [formVariation_register, eval_square_one]
  change _ + registerDerivative (Program.empty.push (inputForm 0 0) (inputForm 0 0)) d.1 0 = _
  rw [firstRegisterDerivative]
  simp only [eval_inputForm, eval_square_empty (d.1 0).1, eval_square_empty (d.1 0).2]
  simp only [map_add]
  ring

theorem square_J_readout_coordinates (a b c : ℂ) :
    J squareTarget (0, fun _ => ![a, b, c]) () = C a + C b * X 0 + C c * X 0 ^ 2 := by
  rw [J_readout_only]
  exact eval_square_one ![a, b, c]

private theorem square_output : squareTarget.output () = (X 0 : Polynomials 1) ^ 2 := by
  change firstSquare.output (registerForm 0) = _
  rw [Program.output, eval_registerForm, firstSquare_register]

private theorem square_prefix_J (d : PrefixDirection 1 1 1) :
    J (prefixTuple firstSquare suppliedSquare) d 0 =
      J squareTarget (d.1, fun _ : Unit => d.2 0) () := rfl

private theorem supplied_square_output (i : Fin 1) :
    (prefixTuple firstSquare suppliedSquare).output i = (X 0 : Polynomials 1) ^ 2 :=
  square_output

theorem square_target_response (d : Direction 1 1 Unit) :
    targetResponse firstSquare suppliedSquare squareTarget d () =
      C (d.2 () 0) +
        C (d.2 () 1 + (d.1 0).1 0 + (d.1 0).2 0) * X 0 ^ 2 +
        C (d.2 () 2 + (d.1 0).1 1 + (d.1 0).2 1) * X 0 ^ 4 := by
  change replaySubstitution firstSquare suppliedSquare (J squareTarget d ()) = _
  rw [square_J_coordinates, map_add, map_add, map_mul, map_mul, map_pow,
    replaySquare_substitution]
  simp only [replaySubstitution, aeval_C]
  change C (d.2 () 0) + C (d.2 () 1 + (d.1 0).1 0 + (d.1 0).2 0) * X 0 ^ 2 +
    C (d.2 () 2 + (d.1 0).1 1 + (d.1 0).2 1) * (X 0 ^ 2) ^ 2 = _
  ring

theorem square_prefix_response (d : PrefixDirection 1 1 1) :
    prefixResponse firstSquare suppliedSquare squareTarget d () =
      (2 * X 0 ^ 2) * J squareTarget (d.1, fun _ : Unit => d.2 0) () := by
  change (∑ i : Fin 1, aeval (prefixTuple firstSquare suppliedSquare).output
    (pderiv i (squareTarget.output ())) * J (prefixTuple firstSquare suppliedSquare) d i) = _
  rw [Fin.sum_univ_one, square_output, pderiv_pow, pderiv_X_self, mul_one, pow_one,
    map_mul, map_natCast, aeval_X, supplied_square_output, square_prefix_J]
  norm_num

/-- The independently assembled frame sees both a moving prefix input to
the target square and a direct change of the target output. -/
theorem square_instruction_replay_control :
    let dQ : PrefixDirection 1 1 1 := (0, fun _ => ![0, 1, 0])
    let dP : Direction 1 1 Unit := (0, fun _ => ![1, 0, 0])
    let F := instructionRankedReplay firstSquare suppliedSquare squareTarget
    let w := instructionRankedWitness firstSquare suppliedSquare squareTarget dQ dP
    (F.observe w.val + F.direct (dQ, dP)) () = 2 * (X 0 : Polynomials 1) ^ 3 + 1 := by
  dsimp only
  rw [instructionRankedWitness_readout, Pi.add_apply, square_prefix_response,
    square_J_readout_coordinates, square_target_response]
  simp
  ring

theorem square_target_image_iff (q : Polynomials 1) :
    (fun _ : Unit => q) ∈ transportedImage firstSquare suppliedSquare squareTarget ↔
      ∃ a b c : ℂ, q = C a + C b * X 0 ^ 2 + C c * X 0 ^ 4 := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨_, _, _, (congrFun hd ()).symm.trans (square_target_response d)⟩
  · rintro ⟨a,b,c,rfl⟩
    refine ⟨(0, fun _ => ![a,b,c]), funext fun i => ?_⟩
    cases i
    rw [square_target_response]
    simp

theorem square_prefix_image_iff (q : Polynomials 1) :
    (fun _ : Unit => q) ∈ prefixImage firstSquare suppliedSquare squareTarget ↔
      ∃ a b c : ℂ, q = C a * X 0 ^ 2 + C b * X 0 ^ 3 + C c * X 0 ^ 4 := by
  constructor
  · rintro ⟨d, hd⟩
    rw [← congrFun hd (), square_prefix_response, square_J_coordinates]
    refine ⟨2 * d.2 0 0, 2 * (d.2 0 1 + (d.1 0).1 0 + (d.1 0).2 0),
      2 * (d.2 0 2 + (d.1 0).1 1 + (d.1 0).2 1), ?_⟩
    simp only [map_mul, map_ofNat]
    ring
  · rintro ⟨a,b,c,rfl⟩
    refine ⟨(0, fun _ => ![a / 2, b / 2, c / 2]), funext fun i => ?_⟩
    cases i
    rw [square_prefix_response, square_J_readout_coordinates]
    have h (z : ℂ) : (2 : Polynomials 1) * C (z / 2) = C z := by
      rw [← map_ofNat C 2, ← map_mul]
      congr 1
      ring
    calc
      (2 * (X 0 : Polynomials 1) ^ 2) * (C (a / 2) + C (b / 2) * X 0 + C (c / 2) * X 0 ^ 2) =
        (2 * C (a / 2)) * X 0 ^ 2 + (2 * C (b / 2)) * X 0 ^ 3 +
        (2 * C (c / 2)) * X 0 ^ 4 := by ring
      _ = _ := by rw [h a, h b, h c]

theorem square_overlap_iff (q : Polynomials 1) :
    (fun _ : Unit => q) ∈
      transportedImage firstSquare suppliedSquare squareTarget ⊓
        prefixImage firstSquare suppliedSquare squareTarget ↔
      ∃ a b : ℂ, q = C a * X 0 ^ 2 + C b * X 0 ^ 4 := by
  constructor
  · rintro ⟨hu, hw⟩
    obtain ⟨a,b,c,he⟩ := (square_target_image_iff q).1 hu
    obtain ⟨d,e,f,hf⟩ := (square_prefix_image_iff q).1 hw
    have hz := congrArg (coeffAddMonoidHom (Finsupp.single (0 : Fin 1) 3)) (he.symm.trans hf)
    have hn : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 3 := by
      intro h
      have h' := congrFun (congrArg DFunLike.coe h) 0
      simp at h'
    have hzero : e = 0 := by
      simpa [map_add, coeff_C_mul, coeff_C, coeff_X_pow, hn] using hz.symm
    exact ⟨d, f, by simpa [hzero] using hf⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨(square_target_image_iff _).2 ⟨0,a,b,by simp⟩,
      (square_prefix_image_iff _).2 ⟨a,0,b,by simp⟩⟩

theorem square_joint_image_iff (q : Polynomials 1) :
    (fun _ : Unit => q) ∈ jointImage firstSquare suppliedSquare squareTarget ↔
      ∃ a b c d : ℂ, q = C a + C b * X 0 ^ 2 + C c * X 0 ^ 3 + C d * X 0 ^ 4 := by
  constructor
  · intro h
    obtain ⟨u, hu, w, hw, hsum⟩ := Submodule.mem_sup.mp h
    rw [show u = (fun _ : Unit => u ()) from funext fun i => by cases i; rfl] at hu
    rw [show w = (fun _ : Unit => w ()) from funext fun i => by cases i; rfl] at hw
    obtain ⟨a, b, c, hu⟩ := (square_target_image_iff _).mp hu
    obtain ⟨d, e, f, hw⟩ := (square_prefix_image_iff _).mp hw
    have he : u () + w () = q := congrFun hsum ()
    rw [hu, hw] at he
    refine ⟨a, b + d, e, c + f, he.symm.trans ?_⟩
    simp only [map_add]
    ring
  · rintro ⟨a,b,c,d,rfl⟩
    refine Submodule.mem_sup.mpr ⟨fun _ => C a + C b * X 0 ^ 2 + C d * X 0 ^ 4,
      (square_target_image_iff _).2 ⟨a,b,d,rfl⟩,
      fun _ => C c * X 0 ^ 3, (square_prefix_image_iff _).2 ⟨0,c,0,by simp⟩, ?_⟩
    funext i
    simp only [Pi.add_apply]
    ring

private theorem degree_four_form (q : Polynomials 1) (hq : q.totalDegree ≤ 4) :
    ∃ a b c d e : ℂ, q = C a + C b * X 0 + C c * X 0 ^ 2 + C d * X 0 ^ 3 + C e * X 0 ^ 4 := by
  let E := uniqueAlgEquiv ℂ (Fin 1)
  let p := E q
  have hp : p.natDegree ≤ 4 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (by
    intro n hn
    change (uniqueAlgEquiv ℂ (Fin 1) q).coeff n = 0
    rw [coeff_uniqueAlgEquiv]
    apply coeff_eq_zero_of_totalDegree_lt
    change q.totalDegree < (Finsupp.single (0 : Fin 1) n).sum (fun _ a => a)
    simpa using hq.trans_lt hn)
  have h := p.as_sum_range_C_mul_X_pow' (show p.natDegree < 5 from Nat.lt_succ_of_le hp)
  refine ⟨p.coeff 0,p.coeff 1,p.coeff 2,p.coeff 3,p.coeff 4,E.injective ?_⟩
  change p = _
  have hc (a : ℂ) : E (C a) = Polynomial.C a := eval₂_C _ _ _
  have hx : E (X (0 : Fin 1)) = Polynomial.X := eval₂_X _ _ _
  simp only [map_add, map_mul, map_pow, hc, hx]
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one, zero_add] using h

theorem square_full_image_iff (q : Polynomials 1) :
    (fun _ : Unit => q) ∈ LinearMap.range (J (replayTuple firstSquare suppliedSquare squareTarget)) ↔
      ∃ a b c d e : ℂ, q = C a + C b * X 0 + C c * X 0 ^ 2 + C d * X 0 ^ 3 + C e * X 0 ^ 4 := by
  constructor
  · rintro ⟨v, hv⟩
    rw [← congrFun hv ()]
    exact degree_four_form _ (J_degree_le _ _ ())
  · rintro ⟨a,b,c,d,e,rfl⟩
    let Z := LinearMap.range (J (replayTuple firstSquare suppliedSquare squareTarget))
    have h₁ : (fun _ : Unit => C a + C c * X 0 ^ 2 + C d * X 0 ^ 3 + C e * X 0 ^ 4) ∈ Z :=
      jointImage_le_full _ _ _ ((square_joint_image_iff _).2 ⟨a,c,d,e,rfl⟩)
    have hx : (fun _ : Unit => (X 0 : Polynomials 1)) ∈ Z :=
      ⟨inputReadoutDirection, funext fun i => by cases i; exact inputReadout_J _⟩
    have h₂ : (fun _ : Unit => C b * X 0) ∈ Z := by
      simpa only [Pi.smul_def, smul_eq_C_mul] using Z.smul_mem b hx
    have h := Z.add_mem h₁ h₂
    convert h using 1
    funext i
    simp only [Pi.add_apply]
    ring

theorem identity_target_image_iff (q : Polynomials 1) :
    (fun _ : Unit => q) ∈ transportedImage firstSquare suppliedSquare identityTarget ↔
      ∃ a b : ℂ, q = C a + C b * X 0 ^ 2 := by
  have h (d : Direction 1 0 Unit) :
      targetResponse firstSquare suppliedSquare identityTarget d () =
        C (d.2 () 0) + C (d.2 () 1) * X 0 ^ 2 := by
    change replaySubstitution firstSquare suppliedSquare (J identityTarget d ()) = _
    have hd : d = (0, d.2) := Prod.ext (funext fun i => i.elim0) rfl
    have hJ : J identityTarget d () = C (d.2 () 0) + C (d.2 () 1) * X 0 := by
      conv_lhs => rw [hd, J_readout_only]
      exact eval_square_empty (d.2 ())
    rw [hJ, map_add, map_mul, replaySquare_substitution]
    simp only [replaySubstitution, aeval_C]
    rfl
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨_, _, (congrFun hd ()).symm.trans (h d)⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨(0, fun _ => ![a,b]), funext fun i => by cases i; exact h _⟩

theorem identity_prefix_response (d : PrefixDirection 1 1 1) :
    prefixResponse firstSquare suppliedSquare identityTarget d () =
      J squareTarget (d.1, fun _ : Unit => d.2 0) () := by
  change (∑ i : Fin 1, aeval (prefixTuple firstSquare suppliedSquare).output
    (pderiv i (identityTarget.output ())) * J (prefixTuple firstSquare suppliedSquare) d i) = _
  have h : identityTarget.output () = (X 0 : Polynomials 1) := by
    exact eval_inputForm _ _
  rw [h, Fin.sum_univ_one, pderiv_X_self, map_one, one_mul, square_prefix_J]

theorem identity_prefix_eq_full :
    prefixImage firstSquare suppliedSquare identityTarget =
      LinearMap.range (J (replayTuple firstSquare suppliedSquare identityTarget)) := by
  rw [replayIdentity_square]
  ext q
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨(d.1, fun _ => d.2 0), funext fun i => ?_⟩
    cases i
    exact (identity_prefix_response d).symm.trans (congrFun hd ())
  · rintro ⟨d, hd⟩
    refine ⟨(d.1, fun _ => d.2 ()), funext fun i => ?_⟩
    cases i
    exact (identity_prefix_response _).trans (congrFun hd ())

theorem identity_joint_eq_full :
    jointImage firstSquare suppliedSquare identityTarget =
      LinearMap.range (J (replayTuple firstSquare suppliedSquare identityTarget)) :=
  le_antisymm (jointImage_le_full _ _ _) (identity_prefix_eq_full.ge.trans le_sup_right)

/-- The original-input readout in the full replay supplies a direction
that neither constituent can supply jointly. -/
theorem square_joint_image_strict :
    jointImage firstSquare suppliedSquare squareTarget <
      LinearMap.range (J (replayTuple firstSquare suppliedSquare squareTarget)) := by
  refine lt_of_le_of_ne (jointImage_le_full _ _ _) (fun h => ?_)
  have hx : (fun _ : Unit => (X 0 : Polynomials 1)) ∈
      LinearMap.range (J (replayTuple firstSquare suppliedSquare squareTarget)) :=
    ⟨inputReadoutDirection, funext fun i => by cases i; exact inputReadout_J _⟩
  rw [← h] at hx
  obtain ⟨u, hu, w, hw, hsum⟩ := Submodule.mem_sup.mp hx
  have hu' : (fun _ : Unit => u ()) ∈ transportedImage firstSquare suppliedSquare squareTarget := by
    have he : (fun _ : Unit => u ()) = u := funext fun i => by cases i; rfl
    rwa [he]
  have hw' : (fun _ : Unit => w ()) ∈ prefixImage firstSquare suppliedSquare squareTarget := by
    have he : (fun _ : Unit => w ()) = w := funext fun i => by cases i; rfl
    rwa [he]
  obtain ⟨a,b,c,habc⟩ := (square_target_image_iff _).mp hu'
  obtain ⟨d,e,f,hdef⟩ := (square_prefix_image_iff _).mp hw'
  have he : u () + w () = (X 0 : Polynomials 1) := congrFun hsum ()
  rw [habc, hdef] at he
  let j : Fin 1 →₀ ℕ := Finsupp.single 0 1
  have hn : (0 : Fin 1 →₀ ℕ) ≠ j := by
    intro hz
    have ht := congrFun (congrArg DFunLike.coe hz) 0
    simp [j] at ht
  have hz := congrArg (coeffAddMonoidHom j) he
  simp [j, map_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X] at hz
  simp [j] at hn
  simp [hn] at hz

end Incidence.ProductWitnessTangent
