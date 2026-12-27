module

public import CRT.Algebraic.Deformation.Lifting.ExactImage

/-!
# Mixed coefficients of tuple programs

Use `tensorOfOutput` for the mixed part of a marked program. A tensor
decomposition counts separate rank-one terms, a different resource.
-/

@[expose] public section

namespace Incidence.BilinearTensor

open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration
open ProductWitnessTangent ProjectiveProductPrograms

/-- One rectangular coefficient array per output. -/
abbrev Tensor (m n k : ℕ) := Fin k → Fin m → Fin n → ℂ

/-- A shared summand consists of one form on each input block and a vector
of output weights. Zero summands are allowed. -/
structure Decomposition (m n k t : ℕ) where
  left : Fin t → Fin m → ℂ
  right : Fin t → Fin n → ℂ
  weight : Fin k → Fin t → ℂ

def Decomposition.tensor (d : Decomposition m n k t) : Tensor m n k :=
  fun a i j => ∑ s, d.weight a s * d.left s i * d.right s j

/-- Read a square output array as a matrix. -/
def slice (T : Tensor n n k) (i : Fin k) : Matrix (Fin n) (Fin n) ℂ := T i

/-- Strassen's square slice equation for n shared separated terms.
The adjugate formulation includes singular base slices. -/
theorem Decomposition.slice_adjugate_commute (d : Decomposition n n k n)
    (a b c : Fin k) :
    (slice d.tensor b) *
        Matrix.adjugate (slice d.tensor a) * (slice d.tensor c) =
      (slice d.tensor c) *
        Matrix.adjugate (slice d.tensor a) * (slice d.tensor b) := by
  classical
  let L : Matrix (Fin n) (Fin n) ℂ := fun i s => d.left s i
  let R : Matrix (Fin n) (Fin n) ℂ := d.right
  let D (i : Fin k) := Matrix.diagonal (d.weight i)
  have factor (i : Fin k) : (slice d.tensor i) = L * D i * R := by
    ext u v
    change _ = ∑ s, (L * D i) u s * R s v
    unfold slice Decomposition.tensor
    apply Finset.sum_congr rfl
    intro j _
    rw [show (L * D i) u j = L u j * d.weight i j from Matrix.mul_diagonal _ _ _ _]
    change _ * _ * _ = (d.left j u * d.weight i j) * d.right j v
    ring
  have contract (i j : Fin k) :
      L * D i * R * (L * D a * R).adjugate * (L * D j * R) =
        (L.det * R.det) • (L * (D i * (D a).adjugate * D j) * R) := by
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
    calc
      _ = L * D i * (R * R.adjugate) * (D a).adjugate *
          (L.adjugate * L) * D j * R := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.mul_adjugate, Matrix.adjugate_mul]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          smul_smul, Matrix.mul_assoc]
  rw [factor b, factor a, factor c, contract, contract]
  congr 2
  simp [D, Matrix.adjugate_diagonal, Matrix.diagonal_mul_diagonal, mul_comm, mul_left_comm, mul_assoc]


def leftOperand (u : Fin m → ℂ) (s : ℕ) : AffineForm (m + n) s :=
  Fin.addCases (fun _ => 0) (Fin.addCases (Fin.addCases u (fun _ => 0)) (fun _ => 0))

def rightOperand (v : Fin n → ℂ) (s : ℕ) : AffineForm (m + n) s :=
  Fin.addCases (fun _ => 0) (Fin.addCases (Fin.addCases (fun _ => 0) v) (fun _ => 0))

/-- Read a weighted sum of registers with all other slots zero. -/
def linearReadout (w : Fin t → ℂ) : AffineForm r t :=
  Fin.addCases (fun _ => 0) (Fin.addCases (fun _ => 0) w)

/-- A linear form on the first input block. -/
noncomputable def leftPolynomial (u : Fin m → ℂ) : Polynomials (m + n) :=
  ∑ i, C (u i) * X (Fin.castAdd n i)

/-- A linear form on the second input block. -/
noncomputable def rightPolynomial (v : Fin n → ℂ) : Polynomials (m + n) :=
  ∑ j, C (v j) * X (Fin.natAdd m j)

theorem leftOperand_eval (u : Fin m → ℂ) (v : Fin s → Polynomials (m + n)) :
    (leftOperand u s).eval v = leftPolynomial u := by
  rw [AffineForm.eval]
  simp [leftOperand, leftPolynomial, basis, Fin.sum_univ_add, smul_eq_C_mul]

theorem rightOperand_eval (u : Fin n → ℂ) (v : Fin s → Polynomials (m + n)) :
    (rightOperand u s).eval v = rightPolynomial u := by
  rw [AffineForm.eval]
  simp [rightOperand, rightPolynomial, basis, Fin.sum_univ_add, smul_eq_C_mul]

theorem linearReadout_eval (w : Fin t → ℂ) (v : Fin t → Polynomials r) :
    (linearReadout w).eval v = ∑ j, C (w j) * v j := by
  rw [AffineForm.eval]
  simp [linearReadout, basis, Fin.sum_univ_add, smul_eq_C_mul]

/-- Fill the actual registers in newest-first order with separated products. -/
def separatedProgram : {t : ℕ} → (Fin t → Fin m → ℂ) → (Fin t → Fin n → ℂ) → Program (m+n) t
  | 0, _, _ => .empty
  | t+1, u, v =>
    (separatedProgram (u ∘ Fin.succ) (v ∘ Fin.succ)).push
      (leftOperand (u 0) t) (rightOperand (v 0) t)

/-- Each register realizes exactly its pair of input forms. -/
theorem separatedProgram_register {t : ℕ} (u : Fin t → Fin m → ℂ) (v : Fin t → Fin n → ℂ)
    (j : Fin t) : (separatedProgram u v).registers j = leftPolynomial (u j) * rightPolynomial (v j) := by
  induction t with
  | zero => exact j.elim0
  | succ t ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [separatedProgram, Program.registers, leftOperand_eval, rightOperand_eval]
    · exact ih (u ∘ Fin.succ) (v ∘ Fin.succ) k

/-- Compile the separated rows and their shared linear readouts. -/
def Decomposition.program (d : Decomposition m n k t) : TupleProgram (m + n) t (Fin k) :=
  ⟨separatedProgram d.left d.right, fun a => linearReadout (d.weight a)⟩

/-- The allowed slot syntax has no constant or earlier-register terms in
operands and uses only the shared registers in the output forms. -/
def IsSeparated (p : TupleProgram (m + n) t (Fin k)) : Prop :=
  ∃ d : Decomposition m n k t, p = d.program

def LeftSlots (f : AffineForm (m+n) s) : Prop :=
  f (constantSlot (m+n) s) = 0 ∧
  (∀ j : Fin n, f (inputSlot s (Fin.natAdd m j)) = 0) ∧
  (∀ j : Fin s, f (registerSlot j) = 0)

def RightSlots (f : AffineForm (m+n) s) : Prop :=
  f (constantSlot (m+n) s) = 0 ∧
  (∀ i : Fin m, f (inputSlot s (Fin.castAdd n i)) = 0) ∧
  (∀ j : Fin s, f (registerSlot j) = 0)

def ReadoutSlots (f : AffineForm r s) : Prop :=
  f (constantSlot r s) = 0 ∧ ∀ i : Fin r, f (inputSlot s i) = 0

theorem leftSlots_iff (f : AffineForm (m+n) s) :
    LeftSlots f ↔ ∃ u : Fin m → ℂ, f = leftOperand u s := by
  constructor
  · rintro ⟨hc, hi, hj⟩
    refine ⟨fun i => f (inputSlot s (Fin.castAdd n i)), ?_⟩
    funext q
    refine Fin.addCases (fun a => ?_) (Fin.addCases (Fin.addCases (fun i => ?_) (fun i => ?_))
      (fun j => ?_)) q
    · have ha : a = 0 := Fin.eq_zero a
      subst a
      simpa [leftOperand, constantSlot] using hc
    · simpa [leftOperand, registerSlot] using hj j
    · simp [leftOperand, inputSlot]
    · simpa [leftOperand, inputSlot] using hi i
  · rintro ⟨u, rfl⟩
    simp [LeftSlots, leftOperand, constantSlot, inputSlot, registerSlot]

theorem rightSlots_iff (f : AffineForm (m+n) s) :
    RightSlots f ↔ ∃ u : Fin n → ℂ, f = rightOperand u s := by
  constructor
  · rintro ⟨hc, hi, hj⟩
    refine ⟨fun i => f (inputSlot s (Fin.natAdd m i)), ?_⟩
    funext q
    refine Fin.addCases (fun a => ?_) (Fin.addCases (Fin.addCases (fun i => ?_) (fun i => ?_))
      (fun j => ?_)) q
    · have ha : a = 0 := Fin.eq_zero a
      subst a
      simpa [rightOperand, constantSlot] using hc
    · simpa [rightOperand, registerSlot] using hj j
    · simpa [rightOperand, inputSlot] using hi i
    · simp [rightOperand, inputSlot]
  · rintro ⟨u, rfl⟩
    simp [RightSlots, rightOperand, constantSlot, inputSlot, registerSlot]

theorem readoutSlots_iff (f : AffineForm r t) :
    ReadoutSlots f ↔ ∃ w : Fin t → ℂ, f = linearReadout w := by
  constructor
  · rintro ⟨hc, hi⟩
    refine ⟨fun j => f (registerSlot j), ?_⟩
    funext q
    refine Fin.addCases (fun a => ?_) (Fin.addCases (fun i => ?_) (fun j => ?_)) q
    · have ha : a = 0 := Fin.eq_zero a
      subst a
      simpa [linearReadout, constantSlot] using hc
    · simpa [linearReadout, inputSlot] using hi i
    · simp [linearReadout, registerSlot]
  · rintro ⟨w, rfl⟩
    simp [ReadoutSlots, linearReadout, constantSlot, inputSlot]

/-- Inspect the actual operands, including every forbidden slot. -/
def SeparatedOperands : {s : ℕ} → Program (m+n) s → Prop
  | _, .empty => True
  | _, .push p l h => SeparatedOperands p ∧ LeftSlots l ∧ RightSlots h

theorem separatedOperands_iff (p : Program (m+n) t) :
    SeparatedOperands p ↔ ∃ (u : Fin t → Fin m → ℂ) (v : Fin t → Fin n → ℂ),
      p = separatedProgram u v := by
  constructor
  · induction p with
    | empty =>
      intro _
      exact ⟨Fin.elim0, Fin.elim0, rfl⟩
    | push p l h ih =>
      rintro ⟨hp, hl, hh⟩
      obtain ⟨u, v, rfl⟩ := ih hp
      obtain ⟨l, rfl⟩ := (leftSlots_iff _).mp hl
      obtain ⟨h, rfl⟩ := (rightSlots_iff _).mp hh
      exact ⟨Fin.cons l u, Fin.cons h v, rfl⟩
  · rintro ⟨u, v, rfl⟩
    induction t with
    | zero => trivial
    | succ t ih =>
      exact ⟨ih (u ∘ Fin.succ) (v ∘ Fin.succ), (leftSlots_iff _).mpr ⟨_, rfl⟩,
        (rightSlots_iff _).mpr ⟨_, rfl⟩⟩

theorem isSeparated_iff_slots (p : TupleProgram (m+n) t (Fin k)) :
    IsSeparated p ↔ SeparatedOperands p.program ∧ ∀ a, ReadoutSlots (p.readout a) := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨(separatedOperands_iff _).mpr ⟨_, _, rfl⟩, fun a =>
      (readoutSlots_iff _).mpr ⟨d.weight a, rfl⟩⟩
  · obtain ⟨p, g⟩ := p
    rintro ⟨hp, hg⟩
    obtain ⟨u, v, rfl⟩ := (separatedOperands_iff _).mp hp
    choose w hw using fun a => (readoutSlots_iff _).mp (hg a)
    exact ⟨⟨u, v, w⟩, congrArg (TupleProgram.mk (separatedProgram u v)) (funext hw)⟩

noncomputable def crossExponent (i : Fin m) (j : Fin n) : Fin (m+n) →₀ ℕ :=
  Finsupp.single (Fin.castAdd n i) 1 + Finsupp.single (Fin.natAdd m j) 1

theorem crossExponent_injective :
    Function.Injective (fun ij : Fin m × Fin n => crossExponent ij.1 ij.2) := by
  intro a b h
  have hd (i : Fin m) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd m j := by
    intro he
    have hv := congrArg Fin.val he
    have hi := i.isLt
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  apply Prod.ext
  · have e := congrArg (fun f : Fin (m+n) →₀ ℕ => f (Fin.castAdd n a.1)) h
    by_contra hn
    simp [crossExponent, hd, hn] at e
  · have e := congrArg (fun f : Fin (m+n) →₀ ℕ => f (Fin.natAdd m a.2)) h
    by_contra hn
    simp [crossExponent, hd, hn] at e

/-- Extract only coefficients with one variable from each input block. -/
noncomputable def tensorOfOutput (p : TupleProgram (m+n) t (Fin k)) : Tensor m n k :=
  fun a i j => (p.output a).coeff (crossExponent i j)

theorem mixed_coefficient (u : Fin m → ℂ) (v : Fin n → ℂ) (i : Fin m) (j : Fin n) :
    (leftPolynomial u * rightPolynomial v).coeff (crossExponent i j) = u i * v j := by
  classical
  unfold leftPolynomial rightPolynomial
  simp only [Finset.sum_mul, Finset.mul_sum, coeff_sum, C_mul_X_eq_monomial, monomial_mul_monomial]
  have entry (a : Fin m) (b : Fin n) :
      (monomial (crossExponent a b) (u a * v b)).coeff (crossExponent i j) =
        if a = i ∧ b = j then u a * v b else 0 := by
    rw [coeff_monomial]
    congr 1
    exact propext ⟨fun h => Prod.mk.inj (crossExponent_injective h),
      fun ⟨ha, hb⟩ => by subst a; subst b; rfl⟩
  rw [Finset.sum_comm]
  change (∑ a, ∑ b, (monomial (crossExponent a b) (u a * v b)).coeff (crossExponent i j)) = _
  simp_rw [entry]
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

theorem Decomposition.output_tensor (d : Decomposition m n k t) :
    tensorOfOutput d.program = d.tensor := by
  funext a i j
  change ((linearReadout (d.weight a)).eval
    (separatedProgram d.left d.right).registers).coeff (crossExponent i j) = _
  rw [linearReadout_eval, coeff_sum]
  unfold Decomposition.tensor
  apply Finset.sum_congr rfl
  intro s _
  rw [coeff_C_mul, separatedProgram_register, mixed_coefficient, mul_assoc]

/-- Reconstruct every output polynomial from the mixed coefficients. -/
noncomputable def tensorPolynomial (T : Tensor m n k) (a : Fin k) : Polynomials (m+n) :=
  ∑ i, ∑ j, monomial (crossExponent i j) (T a i j)

theorem Decomposition.output_polynomial (d : Decomposition m n k t) (a : Fin k) :
    d.program.output a = tensorPolynomial d.tensor a := by
  change (linearReadout (d.weight a)).eval (separatedProgram d.left d.right).registers = _
  rw [linearReadout_eval]
  simp_rw [separatedProgram_register]
  unfold tensorPolynomial Decomposition.tensor leftPolynomial rightPolynomial
  simp only [Finset.sum_mul, Finset.mul_sum, C_mul_X_eq_monomial,
    monomial_mul_monomial, C_mul_monomial, crossExponent, map_sum]
  conv_lhs =>
    enter [2, u]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro u _
  rw [mul_assoc]

theorem separated_output_recovery (p : TupleProgram (m+n) t (Fin k)) (hp : IsSeparated p) :
    p.output = tensorPolynomial (tensorOfOutput p) := by
  obtain ⟨d, rfl⟩ := hp
  rw [d.output_tensor]
  exact funext d.output_polynomial

theorem separated_output_support (p : TupleProgram (m+n) t (Fin k)) (hp : IsSeparated p)
    (a : Fin k) {e : Fin (m+n) →₀ ℕ} (he : ¬ ∃ i j, crossExponent i j = e) :
    (p.output a).coeff e = 0 := by
  classical
  rw [separated_output_recovery p hp]
  unfold tensorPolynomial
  simp only [coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_monomial]
  exact ite_eq_right (fun h => he ⟨i, j, h⟩)

theorem restricted_attainability (T : Tensor m n k) :
    (∃ p : TupleProgram (m+n) t (Fin k), IsSeparated p ∧ tensorOfOutput p = T) ↔
      ∃ d : Decomposition m n k t, d.tensor = T := by
  constructor
  · rintro ⟨p, ⟨d, rfl⟩, h⟩
    exact ⟨d, d.output_tensor.symm.trans h⟩
  · rintro ⟨d, rfl⟩
    exact ⟨d.program, ⟨d, rfl⟩, d.output_tensor⟩

def costImage (m n k t : ℕ) : Set (Tensor m n k) :=
  Set.range (@Decomposition.tensor m n k t)

theorem border_slice_adjugate_commute {T : Tensor n n k}
    (hT : T ∈ closure (costImage n n k n)) (a b c : Fin k) :
    (slice T b) * Matrix.adjugate (slice T a) * (slice T c) =
      (slice T c) * Matrix.adjugate (slice T a) * (slice T b) := by
  let S (i : Fin k) (U : Tensor n n k) : Matrix (Fin n) (Fin n) ℂ := U i
  have hs (i : Fin k) : Continuous (S i) := continuous_apply i
  have hadj : Continuous (fun U => (S a U).adjugate) := by
    apply continuous_matrix
    intro i j
    simp only [Matrix.adjugate_apply]
    apply Continuous.matrix_det
    apply continuous_matrix
    intro u v
    classical
    by_cases h : u = j
    · subst u; simp only [Matrix.updateRow_self]; exact continuous_const
    · simp only [Matrix.updateRow_ne h]
      exact (continuous_apply v).comp ((continuous_apply u).comp (hs a))
  have hc (i j : Fin k) : Continuous (fun U => S i U * (S a U).adjugate * S j U) :=
    ((hs i).matrix_mul hadj).matrix_mul (hs j)
  exact closure_minimal (by rintro _ ⟨d,rfl⟩; exact d.slice_adjugate_commute a b c)
    (isClosed_eq (hc b c) (hc c b)) hT


def Decomposition.pad (d : Decomposition m n k t) : Decomposition m n k (t + 1) :=
  ⟨Fin.addCases d.left (fun _ => 0), Fin.addCases d.right (fun _ => 0),
    fun a => Fin.addCases (d.weight a) (fun _ => 0)⟩

theorem Decomposition.pad_tensor (d : Decomposition m n k t) : d.pad.tensor = d.tensor := by
  funext a i j
  simp [Decomposition.pad, Decomposition.tensor, Fin.sum_univ_add,
    Fin.addCases_left, Fin.addCases_right]

theorem costImage_mono (m n k : ℕ) : Monotone (costImage m n k) := by
  apply monotone_nat_of_le_succ
  rintro t _ ⟨d, rfl⟩
  exact ⟨d.pad, d.pad_tensor⟩

theorem mem_costImage_iff_restricted (T : Tensor m n k) :
    T ∈ costImage m n k t ↔
      ∃ p : TupleProgram (m+n) t (Fin k), IsSeparated p ∧ tensorOfOutput p = T :=
  (restricted_attainability T).symm

@[simp] theorem mem_costImage_zero (T : Tensor m n k) :
    T ∈ costImage m n k 0 ↔ T = 0 := by
  constructor
  · rintro ⟨d, rfl⟩
    funext a i j
    simp [Decomposition.tensor]
  · rintro rfl
    refine ⟨⟨Fin.elim0, Fin.elim0, fun _ => Fin.elim0⟩, ?_⟩
    funext a i j
    simp [Decomposition.tensor]

theorem tensorPolynomial_mixed (T : Tensor m n k) (a : Fin k) (i : Fin m) (j : Fin n) :
    (tensorPolynomial T a).coeff (crossExponent i j) = T a i j := by
  classical
  unfold tensorPolynomial
  simp only [coeff_sum]
  have h (u : Fin m) (v : Fin n) :
      (monomial (crossExponent u v) (T a u v)).coeff (crossExponent i j) =
        if u = i ∧ v = j then T a u v else 0 := by
    rw [coeff_monomial]
    congr 1
    exact propext ⟨fun e => Prod.mk.inj (crossExponent_injective e),
      fun ⟨hu, hv⟩ => by subst u; subst v; rfl⟩
  simp_rw [h]
  rw [Finset.sum_eq_single i]
  · simp
  · intro u _ hu
    simp [hu]
  · simp

theorem crossBox_exists (hbox : 2 ≤ 2 ^ ambient) (i : Fin m) (j : Fin n) :
    ∃ e : DegreeBox (m+n) ambient, boxExponent e = crossExponent i j := by
  apply supported_in_box (f := monomial (crossExponent i j) (1 : ℂ))
  · apply (totalDegree_monomial_le _ _).trans
    change (crossExponent i j).degree ≤ 2 ^ ambient
    rw [crossExponent, map_add]
    simpa using hbox
  · simp

noncomputable def crossBox (hbox : 2 ≤ 2 ^ ambient) (i : Fin m) (j : Fin n) :
    DegreeBox (m+n) ambient :=
  Classical.choose (crossBox_exists hbox i j)

@[simp] theorem boxExponent_crossBox (hbox : 2 ≤ 2 ^ ambient) (i : Fin m) (j : Fin n) :
    boxExponent (crossBox hbox i j) = crossExponent i j :=
  Classical.choose_spec (crossBox_exists hbox i j)

/-- The full finite coefficient box of a reconstructed tensor output. -/
noncomputable def encodeTensor (ambient : ℕ) (T : Tensor m n k) :
    Fin k × DegreeBox (m+n) ambient → ℂ :=
  fun (a, e) => (tensorPolynomial T a).coeff (boxExponent e)

noncomputable def decodeTensor (hbox : 2 ≤ 2 ^ ambient)
    (c : Fin k × DegreeBox (m+n) ambient → ℂ) : Tensor m n k :=
  fun a i j => c (a, crossBox hbox i j)

theorem decodeTensor_encodeTensor (hbox : 2 ≤ 2 ^ ambient) (T : Tensor m n k) :
    decodeTensor hbox (encodeTensor ambient T) = T := by
  funext a i j
  simp [decodeTensor, encodeTensor, tensorPolynomial_mixed]

theorem encodeTensor_continuous :
    Continuous (@encodeTensor m n k ambient) := by
  classical
  apply continuous_pi
  rintro ⟨a, e⟩
  simp only [encodeTensor, tensorPolynomial, coeff_sum, coeff_monomial]
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  by_cases h : crossExponent i j = boxExponent e
  · simp only [h, ite_true]
    fun_prop
  · simp only [h, ite_false]
    exact continuous_const

theorem decodeTensor_continuous (hbox : 2 ≤ 2 ^ ambient) :
    Continuous (decodeTensor (m := m) (n := n) (k := k) hbox) := by
  unfold decodeTensor
  fun_prop

noncomputable def separatedCoefficientImage (m n k t ambient : ℕ) :
    Set (Fin k × DegreeBox (m+n) ambient → ℂ) :=
  (fun (p : TupleProgram (m+n) t (Fin k)) (a, e) => (p.output a).coeff (boxExponent e)) ''
    {p | IsSeparated p}

theorem separatedCoefficientImage_eq (m n k t ambient : ℕ) :
    separatedCoefficientImage m n k t ambient = encodeTensor ambient '' costImage m n k t := by
  ext c
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨tensorOfOutput p, (mem_costImage_iff_restricted _).mpr ⟨p, hp, rfl⟩, ?_⟩
    funext x
    obtain ⟨a, e⟩ := x
    change (tensorPolynomial (tensorOfOutput p) a).coeff (boxExponent e) = _
    rw [← separated_output_recovery p hp]
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨p, hp, ht⟩ := (mem_costImage_iff_restricted _).mp hT
    refine ⟨p, hp, ?_⟩
    funext x
    obtain ⟨a, e⟩ := x
    change (p.output a).coeff (boxExponent e) = _
    rw [separated_output_recovery p hp, ht]
    rfl

theorem separated_exact_iff (hbox : 2 ≤ 2 ^ ambient) (T : Tensor m n k) :
    encodeTensor ambient T ∈ separatedCoefficientImage m n k t ambient ↔
      T ∈ costImage m n k t := by
  rw [separatedCoefficientImage_eq]
  constructor
  · rintro ⟨U, hU, he⟩
    have hh := congrArg (decodeTensor hbox) he
    rw [decodeTensor_encodeTensor, decodeTensor_encodeTensor] at hh
    exact hh ▸ hU
  · intro h
    exact ⟨T, h, rfl⟩

theorem separated_border_iff (hbox : 2 ≤ 2 ^ ambient) (T : Tensor m n k) :
    encodeTensor ambient T ∈ closure (separatedCoefficientImage m n k t ambient) ↔
      T ∈ closure (costImage m n k t) := by
  rw [separatedCoefficientImage_eq]
  constructor
  · intro h
    have hh := image_closure_subset_closure_image (decodeTensor_continuous (m := m) (n := n) (k := k) hbox)
      (Set.mem_image_of_mem (decodeTensor hbox) h)
    rw [decodeTensor_encodeTensor, Set.image_image] at hh
    simpa only [Function.comp_def, decodeTensor_encodeTensor, Set.image_id'] using hh
  · intro h
    exact image_closure_subset_closure_image encodeTensor_continuous
      (Set.mem_image_of_mem (encodeTensor ambient) h)

def W : Tensor 2 2 2 :=
  fun a i j => if a.val + i.val + j.val = 1 then 1 else 0

theorem W_cost_three : W ∈ costImage 2 2 2 3 := by
  let d : Decomposition 2 2 2 3 :=
    ⟨fun s i => if i.val = (if s = 1 then 1 else 0) then 1 else 0,
     fun s j => if j.val = (if s = 2 then 1 else 0) then 1 else 0,
     fun a s => if a.val = (if s = 0 then 1 else 0) then 1 else 0⟩
  refine ⟨d, ?_⟩
  funext a i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [Decomposition.tensor, W, d, Fin.sum_univ_three]

private theorem W_weight_zero (d : Decomposition 2 2 2 2) (h : d.tensor = W)
    (s : Fin 2) : d.weight 1 s = 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j => d.weight 1 s * W 0 i j - d.weight 0 s * W 1 i j
  have hM : M.det = -((d.weight 1 s)^2) := by
    rw [Matrix.det_fin_two]
    simp [M, W, sq]
  have hzero : M.det = 0 := by
    let k : Fin 2 := if s = 0 then 1 else 0
    let c := d.weight 1 s * d.weight 0 k - d.weight 0 s * d.weight 1 k
    have he : M = (Matrix.of fun i j => c * d.left k i * d.right k j) := by
      apply Matrix.ext
      intro i j
      change d.weight 1 s * W 0 i j - d.weight 0 s * W 1 i j = _
      rw [← h]
      unfold Decomposition.tensor
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases s <;> dsimp [k, c] <;> ring
    rw [he, Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    ring
  have hh : -((d.weight 1 s)^2) = 0 := hM.symm.trans hzero
  exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (neg_eq_zero.mp hh)

theorem W_not_cost_two : W ∉ costImage 2 2 2 2 := by
  rintro ⟨d, h⟩
  have hv := congrFun (congrFun (congrFun h 1) 0) 0
  simp [Decomposition.tensor, W, W_weight_zero d h] at hv

/-- A regular coefficient curve, obtained by cancelling the pole in the
difference of two decomposable tensors divided by the parameter. -/
def Wcurve (z : ℂ) : Tensor 2 2 2 :=
  fun a i j => if a.val + i.val + j.val = 0 then 0 else
    z ^ (a.val + i.val + j.val - 1)

theorem Wcurve_zero : Wcurve 0 = W := by
  funext a i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> norm_num [Wcurve, W]

theorem Wcurve_cost_two {z : ℂ} (hz : z ≠ 0) : Wcurve z ∈ costImage 2 2 2 2 := by
  let f (i : Fin 2) : ℂ := if i = 0 then 1 else z
  let e (i : Fin 2) : ℂ := if i = 0 then 1 else 0
  let d : Decomposition 2 2 2 2 :=
    ⟨fun s i => if s = 0 then f i else e i,
     fun s j => if s = 0 then f j else e j,
     fun a s => if s = 0 then f a / z else -e a / z⟩
  refine ⟨d, ?_⟩
  funext a i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [d, f, e, Wcurve, Decomposition.tensor, Fin.sum_univ_two, hz]
  all_goals field_simp
  norm_num

theorem W_border_two : W ∈ closure (costImage 2 2 2 2) := by
  have hc : Continuous Wcurve := by
    apply continuous_pi
    intro a
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    unfold Wcurve
    by_cases h : a.val + i.val + j.val = 0
    · simp only [h, ite_true]
      exact continuous_const
    · simp only [h, ite_false]
      fun_prop
  have hz : (0 : ℂ) ∈ closure ({0}ᶜ : Set ℂ) := dense_compl_singleton 0 0
  rw [← Wcurve_zero]
  apply closure_mono (s := Wcurve '' ({0}ᶜ : Set ℂ)) _ (hc.continuousWithinAt.mem_closure_image hz)
  rintro _ ⟨z, hz, rfl⟩
  exact Wcurve_cost_two hz

/-- A flattening minor rules out even border cost one. -/
theorem W_not_border_one : W ∉ closure (costImage 2 2 2 1) := by
  let score (T : Tensor 2 2 2) := T 0 0 1 * T 1 0 0 - T 1 0 1 * T 0 0 0
  have hc : Continuous score := by unfold score; fun_prop
  have hs : costImage 2 2 2 1 ⊆ {T | score T = 0} := by
    rintro _ ⟨d, rfl⟩
    change score d.tensor = 0
    simp only [score, Decomposition.tensor, Fin.sum_univ_one]
    ring
  intro h
  have he : score W = 0 := closure_minimal hs (isClosed_eq hc continuous_const) h
  norm_num [score, W] at he

theorem W_exact_minimum : IsLeast {t | W ∈ costImage 2 2 2 t} 3 := by
  refine ⟨W_cost_three, ?_⟩
  intro t ht
  change W ∈ costImage 2 2 2 t at ht
  by_contra hn
  exact W_not_cost_two (costImage_mono 2 2 2 (show t ≤ 2 by omega) ht)

theorem W_border_minimum : IsLeast {t | W ∈ closure (costImage 2 2 2 t)} 2 := by
  refine ⟨W_border_two, ?_⟩
  intro t ht
  change W ∈ closure (costImage 2 2 2 t) at ht
  by_contra hn
  exact W_not_border_one (closure_mono (costImage_mono 2 2 2 (show t ≤ 1 by omega)) ht)

/-- The restricted W gap in the full polynomial coefficient coordinates. -/
theorem W_full_coefficient_minima (hbox : 2 ≤ 2 ^ ambient) :
    IsLeast {t | encodeTensor ambient W ∈ separatedCoefficientImage 2 2 2 t ambient} 3 ∧
      IsLeast {t | encodeTensor ambient W ∈ closure (separatedCoefficientImage 2 2 2 t ambient)} 2 := by
  constructor
  · have h : {t | encodeTensor ambient W ∈ separatedCoefficientImage 2 2 2 t ambient} =
        {t | W ∈ costImage 2 2 2 t} := Set.ext fun _ => separated_exact_iff hbox W
    rw [h]
    exact W_exact_minimum
  · have h : {t | encodeTensor ambient W ∈ closure (separatedCoefficientImage 2 2 2 t ambient)} =
        {t | W ∈ closure (costImage 2 2 2 t)} := Set.ext fun _ => separated_border_iff hbox W
    rw [h]
    exact W_border_minimum

end Incidence.BilinearTensor
