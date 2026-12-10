module

public import CRT.Algebraic.Deformation.Lifting.ExactImage

@[expose] public section

namespace Incidence.BilinearTensor

open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration
open ProductWitnessTangent ProjectiveProductPrograms

abbrev Tensor (m n k : ℕ) := Fin k → Fin m → Fin n → ℂ

/-- A shared summand consists of one form on each input block and a vector
of output weights. Zero summands are allowed. -/
structure Decomposition (m n k t : ℕ) where
  left : Fin t → Fin m → ℂ
  right : Fin t → Fin n → ℂ
  weight : Fin k → Fin t → ℂ

def Decomposition.tensor (d : Decomposition m n k t) : Tensor m n k :=
  fun a i j => ∑ s, d.weight a s * d.left s i * d.right s j

def leftOperand (u : Fin m → ℂ) (s : ℕ) : AffineForm (m + n) s :=
  Fin.addCases (fun _ => 0) (Fin.addCases (Fin.addCases u (fun _ => 0)) (fun _ => 0))

def rightOperand (v : Fin n → ℂ) (s : ℕ) : AffineForm (m + n) s :=
  Fin.addCases (fun _ => 0) (Fin.addCases (Fin.addCases (fun _ => 0) v) (fun _ => 0))

def linearReadout (w : Fin t → ℂ) : AffineForm r t :=
  Fin.addCases (fun _ => 0) (Fin.addCases (fun _ => 0) w)

noncomputable def leftPolynomial (u : Fin m → ℂ) : Polynomials (m + n) :=
  ∑ i, C (u i) * X (Fin.castAdd n i)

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

theorem separatedProgram_register {t : ℕ} (u : Fin t → Fin m → ℂ) (v : Fin t → Fin n → ℂ)
    (j : Fin t) : (separatedProgram u v).registers j = leftPolynomial (u j) * rightPolynomial (v j) := by
  induction t with
  | zero => exact j.elim0
  | succ t ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [separatedProgram, Program.registers, leftOperand_eval, rightOperand_eval]
    · exact ih (u ∘ Fin.succ) (v ∘ Fin.succ) k

def Decomposition.program (d : Decomposition m n k t) : TupleProgram (m + n) t (Fin k) :=
  ⟨separatedProgram d.left d.right, fun a => linearReadout (d.weight a)⟩

/-- The allowed slot syntax has no constant or earlier-register terms in
operands and uses only the shared registers in the output forms. -/
def IsSeparated (p : TupleProgram (m + n) t (Fin k)) : Prop :=
  ∃ d : Decomposition m n k t, p = d.program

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

end Incidence.BilinearTensor
