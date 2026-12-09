module

public import CRT.Representations.Sections.PolynomialCircuit
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

namespace Incidence.MELArithmetic

open Polynomial Set
open scoped BigOperators

/-- Coefficients of one, the input, then the previous product registers. -/
abbrev AffineForm (n : ℕ) := Fin (n + 2) → ℂ

noncomputable def basis (registers : Fin n → Polynomial ℂ) : Fin (n + 2) → Polynomial ℂ :=
  Fin.cons 1 (Fin.cons X registers)

noncomputable def AffineForm.eval (form : AffineForm n) (registers : Fin n → Polynomial ℂ) :
    Polynomial ℂ := ∑ i, form i • basis registers i

/-- The newest product gets register zero, leaving previous registers accessible
by successor. Every stage adds one shared product, and both operands are affine forms. -/
inductive Program : ℕ → Type
  | empty : Program 0
  | push : Program n → AffineForm n → AffineForm n → Program (n + 1)

noncomputable def Program.registers : Program n → Fin n → Polynomial ℂ
  | .empty => Fin.elim0
  | .push prev left right =>
    Fin.cons (left.eval prev.registers * right.eval prev.registers) prev.registers

noncomputable def Program.output (p : Program n) (f : AffineForm n) : Polynomial ℂ :=
  f.eval p.registers

noncomputable def Program.span (p : Program n) : Submodule ℂ (Polynomial ℂ) :=
  Submodule.span ℂ (Set.range (basis p.registers))

theorem Program.mem_span_iff (p : Program n) (y : Polynomial ℂ) :
    y ∈ p.span ↔ ∃ f : AffineForm n, p.output f = y :=
  Submodule.mem_span_range_iff_exists_fun ℂ

theorem Program.one_mem (p : Program n) : 1 ∈ p.span :=
  Submodule.subset_span ⟨0, rfl⟩

theorem Program.input_mem (p : Program n) : X ∈ p.span :=
  Submodule.subset_span ⟨1, rfl⟩

theorem Program.span_push (p : Program n) (l r : AffineForm n) :
    p.span ≤ (p.push l r).span := by
  apply Submodule.span_mono
  simp only [basis, Program.registers, Fin.range_cons]
  intro y hy
  rcases hy with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

theorem Program.product_mem (p : Program n) (l r : AffineForm n) :
    p.output l * p.output r ∈ (p.push l r).span :=
  Submodule.subset_span ⟨2, rfl⟩

/-- Schedule a layer of products whose factors are already available in the
old span. The schedule uses each index once, including indices with equal values. -/
theorem Program.schedule {ι : Type*} (p : Program n) (s : Finset ι)
    (v : ι → Polynomial ℂ) (h : ∀ i ∈ s, ∃ a ∈ p.span, ∃ b ∈ p.span, v i = a * b) :
    ∃ q : Program (n + s.card), p.span ≤ q.span ∧ ∀ i ∈ s, v i ∈ q.span := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨p, le_rfl, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨q, hq, hprev⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨a, ha, b, hb, hab⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨l, hl⟩ := (q.mem_span_iff a).mp (hq ha)
    obtain ⟨r, hr⟩ := (q.mem_span_iff b).mp (hq hb)
    rw [Finset.card_insert_of_notMem hi, ← Nat.add_assoc]
    refine ⟨q.push l r, hq.trans (q.span_push l r), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [hab, ← hl, ← hr]
      exact q.product_mem l r
    · exact q.span_push l r (hprev j hj)

/-- Number of coefficient slots in the product instructions, before the readout. -/
def Program.instructionSlots : Program n → ℕ
  | .empty => 0
  | @Program.push n p _ _ => p.instructionSlots + 2 * (n + 2)

/-- Count each scalar multiplication, each addition and each product in a
dense expansion. The starting constant needs no gate. -/
def Program.instructionGates : Program n → ℕ
  | .empty => 0
  | @Program.push n p _ _ => p.instructionGates + (4 * (n + 1) + 1)

theorem Program.slots_with_output (p : Program n) :
    p.instructionSlots + (n + 2) = n ^ 2 + 4 * n + 2 := by
  have h : p.instructionSlots = n ^ 2 + 3 * n := by
    induction p with
    | empty => decide
    | push p _ _ ih => simp only [instructionSlots, ih]; ring
  rw [h]
  ring

theorem Program.gates_with_output (p : Program n) :
    p.instructionGates + 2 * (n + 1) = 2 * n ^ 2 + 5 * n + 2 := by
  have h : p.instructionGates = 2 * n ^ 2 + 3 * n := by
    induction p with
    | empty => decide
    | push p _ _ ih => simp only [instructionGates, ih]; ring
  rw [h]
  ring

/-- A form selecting just one of the available registers, or one of the two
initial basis elements. -/
def AffineForm.select (i : Fin (n + 2)) : AffineForm n := fun j => if j = i then 1 else 0

@[simp] theorem AffineForm.eval_select (i : Fin (n + 2)) (rs : Fin n → Polynomial ℂ) :
    (AffineForm.select i).eval rs = basis rs i := by
  classical
  unfold eval select
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

end Incidence.MELArithmetic
