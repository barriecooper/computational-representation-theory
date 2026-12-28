module

public import CRT.Analytic.MEL.MultivariateAugmentation
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Paying once for a reusable product

A program with `r` inputs and `n` products can read every earlier register when forming the
next two factors. Reusing a register costs no extra product. In the Sharing experiment one
square supplies both inputs to the next multiplication. Compare the separate dense arithmetic
charge in `Program.instructionGates` with the degree obstruction in
`Program.output_degree_le`.
-/

@[expose] public section

namespace Incidence.MELMultivariateArithmetic

open MELMultivariateFiltration
open scoped BigOperators

/-- Constant, then all coordinate variables, then earlier product registers. -/
abbrev AffineForm (r n : ℕ) := Fin (1 + (r + n)) → ℂ

/-- List the unit, input variables and reusable registers in slot order. -/
noncomputable def basis (registers : Fin n → Polynomials r) : Fin (1 + (r + n)) → Polynomials r :=
  Fin.addCases (fun _ => 1) (Fin.addCases MvPolynomial.X registers)

/-- Read a polynomial by applying the affine coefficients to the current basis. -/
noncomputable def AffineForm.eval (form : AffineForm r n) (registers : Fin n → Polynomials r) :
    Polynomials r := ∑ i, form i • basis registers i

/-- Select one basis position of an affine form. -/
def AffineForm.select (i : Fin (1 + (r + n))) : AffineForm r n :=
  fun j => if j = i then 1 else 0

@[simp] theorem AffineForm.eval_select (i : Fin (1 + (r + n))) (rs : Fin n → Polynomials r) :
    (AffineForm.select i).eval rs = basis rs i := by
  classical
  unfold eval select
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- Each push prepends one shared product to the product register block. -/
inductive Program (r : ℕ) : ℕ → Type
  | empty : Program r 0
  | push : Program r n → AffineForm r n → AffineForm r n → Program r (n + 1)

/-- The polynomial state after the last push, newest register first. Reading the same index twice
shares its construction. Equal polynomials at distinct indices still occupy two slots. -/
noncomputable def Program.registers : Program r n → Fin n → Polynomials r
  | .empty => Fin.elim0
  | .push prev left right =>
    Fin.cons (left.eval prev.registers * right.eval prev.registers) prev.registers

/-- Read an affine combination of the constant, inputs and stored products. Allowing another
multiplication here would change the budget in the degree bound. -/
noncomputable def Program.output (p : Program r n) (f : AffineForm r n) : Polynomials r :=
  f.eval p.registers

/-- All affine readouts from one register bank with no additional products. -/
noncomputable def Program.span (p : Program r n) : Submodule ℂ (Polynomials r) :=
  Submodule.span ℂ (Set.range (basis p.registers))

/-- Exactly the elements of the stored span can be read without another product. Membership
supplies readout coefficients for this particular register bank. -/
theorem Program.mem_span_iff (p : Program r n) (y : Polynomials r) :
    y ∈ p.span ↔ ∃ f : AffineForm r n, p.output f = y :=
  Submodule.mem_span_range_iff_exists_fun ℂ

/-- The unit slot supplies the constant one without products. -/
theorem Program.one_mem (p : Program r n) : 1 ∈ p.span := by
  apply Submodule.subset_span
  exact ⟨Fin.castAdd (r + n) 0, by simp [basis]⟩

/-- Every input is available at every stage, even with an empty bank. -/
theorem Program.input_mem (p : Program r n) (i : Fin r) : MvPolynomial.X i ∈ p.span := by
  apply Submodule.subset_span
  exact ⟨Fin.natAdd 1 (Fin.castAdd n i), by simp [basis]⟩

private theorem Program.register_mem (p : Program r n) (i : Fin n) : p.registers i ∈ p.span := by
  apply Submodule.subset_span
  exact ⟨Fin.natAdd 1 (Fin.natAdd r i), by simp [basis]⟩

theorem Program.span_push (p : Program r n) (l h : AffineForm r n) :
    p.span ≤ (p.push l h).span := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  refine Fin.addCases (fun j => ?_) (Fin.addCases (fun j => ?_) (fun j => ?_)) i
  · simpa [basis] using (p.push l h).one_mem
  · simpa [basis] using (p.push l h).input_mem j
  · simpa [basis, registers] using (p.push l h).register_mem j.succ

theorem Program.product_mem (p : Program r n) (l h : AffineForm r n) :
    p.output l * p.output h ∈ (p.push l h).span :=
  (p.push l h).register_mem 0

/-- Schedule a layer of products whose factors are already available in the
old span. The schedule uses each index once, including indices with equal values. -/
theorem Program.schedule {ι : Type*} (p : Program r n) (s : Finset ι)
    (v : ι → Polynomials r) (h : ∀ i ∈ s, ∃ a ∈ p.span, ∃ b ∈ p.span, v i = a * b) :
    ∃ q : Program r (n + s.card), p.span ≤ q.span ∧ ∀ i ∈ s, v i ∈ q.span := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨p, le_rfl, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨q, hq, hprev⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨a, ha, b, hb, hab⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨l, hl⟩ := (q.mem_span_iff a).mp (hq ha)
    obtain ⟨right, hr⟩ := (q.mem_span_iff b).mp (hq hb)
    rw [Finset.card_insert_of_notMem hi, ← Nat.add_assoc]
    refine ⟨q.push l right, hq.trans (q.span_push l right), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [hab, ← hl, ← hr]
      exact q.product_mem l right
    · exact q.span_push l right (hprev j hj)

/-- Dense scalar slots used by the product stages, before the readout. -/
def Program.instructionSlots : Program r n → ℕ
  | .empty => 0
  | @Program.push _ n p _ _ => p.instructionSlots + 2 * (n + r + 1)

/-- Dense expansion tariff, counting scalar multiplication, addition and
the stage product. The constant term is the starting value of each sum. -/
def Program.instructionGates : Program r n → ℕ
  | .empty => 0
  | @Program.push _ n p _ _ => p.instructionGates + (4 * (n + r) + 1)

theorem Program.slots_with_output (p : Program r n) :
    p.instructionSlots + (1 + (r + n)) = n ^ 2 + (2 * r + 2) * n + r + 1 := by
  have h : p.instructionSlots = n ^ 2 + (2 * r + 1) * n := by
    induction p with
    | empty => simp [instructionSlots]
    | push p _ _ ih => simp only [instructionSlots, ih]; ring
  rw [h]
  ring

theorem Program.gates_with_output (p : Program r n) :
    p.instructionGates + 2 * (n + r) = 2 * n ^ 2 + (4 * r + 1) * n + 2 * r := by
  have h : p.instructionGates + n = 2 * n ^ 2 + 4 * r * n := by
    induction p with
    | empty => simp [instructionGates]
    | @push n p l h ih =>
      calc
        _ = (p.instructionGates + n) + (4 * (n + r) + 2) := by
          simp only [instructionGates]; ring
        _ = _ := by rw [ih]; ring
  calc
    _ = (p.instructionGates + n) + (n + 2 * r) := by ring
    _ = _ := by rw [h]; ring

/-- An affine read cannot raise a common degree bound once it covers the original variables. The
premise `1 ≤ d` accounts for those variables even with no stored products. -/
theorem AffineForm.degree_le {d : ℕ} (f : AffineForm r n)
    (rs : Fin n → Polynomials r) (hd : 1 ≤ d) (hr : ∀ i, (rs i).totalDegree ≤ d) :
    (f.eval rs).totalDegree ≤ d := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  apply (MvPolynomial.totalDegree_smul_le (f i) (basis rs i)).trans
  refine Fin.addCases (fun j => ?_) (Fin.addCases (fun j => ?_) (fun j => ?_)) i
  · simp [basis]
  · simpa [basis, MvPolynomial.totalDegree_X] using hd
  · simpa [basis] using hr j

/-- At a push each factor has the preceding degree bound. Multiplication adds the two bounds, so
the worst possible degree doubles at each step. -/
theorem Program.register_degree_le (p : Program r n) (i : Fin n) :
    (p.registers i).totalDegree ≤ 2 ^ n := by
  induction p with
  | empty => exact i.elim0
  | @push n p l h ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have hn : 1 ≤ 2 ^ n := by exact Nat.one_le_pow _ _ (by decide)
      simp only [registers, Fin.cons_zero, pow_succ, Nat.mul_two]
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add (l.degree_le _ hn ih) (h.degree_le _ hn ih))
    · simp only [registers, Fin.cons_succ]
      exact (ih j).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

/-- A lower bound across all witnesses in the shared product model. With one product even an
arbitrary affine readout has degree at most two. Computing the fourth power therefore
requires at least two products. This argument does not bound the dense gate count of an
optimal implementation. -/
theorem Program.output_degree_le (p : Program r n) (f : AffineForm r n) :
    (p.output f).totalDegree ≤ 2 ^ n :=
  f.degree_le p.registers (by exact Nat.one_le_pow _ _ (by decide)) p.register_degree_le

end Incidence.MELMultivariateArithmetic
