module

public import Incidence.BoundedSAT
public import Std.Sat.CNF.Unit
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace Incidence.SATSummary

open Std.Sat

abbrev Bits (k : Nat) := Fin k → Bool
abbrev Relation (k : Nat) := Bits k → Bool

theorem eval_literals (x : V → Bool) (c : CNF.Clause V) :
    c.eval x = c.literals.any (fun (i, p) => x i == p) := by
  induction c using CNF.Clause.inductionOn with
  | empty => simp
  | add c i p ih => simp [CNF.Clause.literals_add, ih, Bool.or_comm]

/-- A clause is false at exactly the row it excludes. -/
def exclude (row : Bits k) : CNF.Clause (Fin k) :=
  CNF.Clause.ofLiterals ((List.finRange k).map fun i => (i, !row i))

theorem eval_exclude (row x : Bits k) :
    (exclude row).eval x = true ↔ x ≠ row := by
  classical
  simp only [eval_literals, exclude, CNF.Clause.literals_ofLiterals, List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨lit, ⟨i, _, rfl⟩, h⟩ rfl
    cases x i <;> simp_all
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ row i := by
      by_contra! hAll
      exact h (funext hAll)
    refine ⟨(i, !row i), ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
    cases hx : x i <;> cases hr : row i <;> simp_all

/-- The forbidden rows can be exponentially many. -/
def compile (r : Relation k) : CNF (Fin k) :=
  ⟨((BoundedSAT.Tree.rows (List.finRange k)).filter fun row => !r row).toArray.map exclude⟩

theorem eval_compile (r : Relation k) (x : Bits k) :
    (compile r).eval x = true ↔ r x = true := by
  obtain ⟨y, hy, he⟩ := BoundedSAT.Tree.rows_cover (List.finRange k) x
  have hx : x ∈ BoundedSAT.Tree.rows (List.finRange k) := by
    rwa [funext (fun i => he i (List.mem_finRange i))]
  simp only [compile, CNF.eval, Array.all_map, List.all_toArray, List.all_eq_true,
    List.mem_filter, Function.comp_def, eval_exclude]
  constructor
  · intro h
    cases hr : r x
    · exact False.elim (h x ⟨hx, by simp [hr]⟩ rfl)
    · rfl
  · intro h row hr he
    subst row
    simp [h] at hr

/-- Pin every boundary variable by a unit clause. -/
def pins (row : Bits k) : CNF (Fin k) :=
  ⟨((List.finRange k).map fun i => CNF.Clause.unit i (row i)).toArray⟩

theorem eval_pins (row x : Bits k) : (pins row).eval x = true ↔ x = row := by
  simp only [pins, CNF.eval, List.all_toArray, List.all_map, Function.comp_def,
    List.all_eq_true, List.mem_finRange, true_implies, CNF.Clause.eval_unit,
    beq_iff_eq]
  exact ⟨funext, fun h i => congrFun h i⟩

theorem pinned_query (r : Relation k) (row : Bits k) :
    (∃ x, (compile r).eval x = true ∧ (pins row).eval x = true) ↔ r row = true := by
  simp only [eval_compile, eval_pins]
  exact ⟨fun ⟨x, hx, he⟩ => he ▸ hx, fun h => ⟨row, h, rfl⟩⟩

theorem summary_injective (encode : CNF (Fin k) → S) (decode : S → Bits k → Bool)
    (exactQuery : ∀ f row, decode (encode f) row = true ↔
      ∃ x, f.eval x = true ∧ (pins row).eval x = true) :
    Function.Injective (fun r => encode (compile r)) := by
  intro r s h
  funext row
  have hr := (exactQuery (compile r) row).trans (pinned_query r row)
  have hs := (exactQuery (compile s) row).trans (pinned_query s row)
  change encode (compile r) = encode (compile s) at h
  rw [h] at hr
  have he := hr.symm.trans hs
  cases er : r row <;> cases es : s row <;> simp [er, es] at he ⊢

theorem card_relations (k : Nat) : Fintype.card (Relation k) = 2 ^ (2 ^ k) := by
  simp [Relation, Bits]

theorem summary_bits (encode : CNF (Fin k) → Bits b) (decode : Bits b → Bits k → Bool)
    (exactQuery : ∀ f row, decode (encode f) row = true ↔
      ∃ x, f.eval x = true ∧ (pins row).eval x = true) : 2 ^ k ≤ b := by
  have h := Fintype.card_le_of_injective _ (summary_injective encode decode exactQuery)
  rw [card_relations] at h
  simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

/-- Equality of two blocks uses two binary implications per coordinate. -/
def equalityCNF (k : Nat) : CNF (Fin k ⊕ Fin k) :=
  ⟨((List.finRange k).flatMap fun i =>
    [(CNF.Clause.unit (.inl i) false).add (.inr i) true,
     (CNF.Clause.unit (.inl i) true).add (.inr i) false]).toArray⟩

theorem equality_clause_count (k : Nat) : (equalityCNF k).clauses.size = 2 * k := by
  simp [equalityCNF, List.length_flatMap, Nat.mul_comm]

theorem equality_clauses_binary (k : Nat) (c : CNF.Clause (Fin k ⊕ Fin k))
    (h : c ∈ (equalityCNF k).clauses) : c.size = 2 := by
  simp only [equalityCNF, List.mem_toArray, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.mem_nil_iff, or_false] at h
  obtain ⟨i, rfl | rfl⟩ := h <;> simp [CNF.Clause.unit_def]

theorem eval_equality (x y : Bits k) :
    (equalityCNF k).eval (Sum.elim x y) = true ↔ x = y := by
  simp only [equalityCNF, CNF.eval, List.all_toArray, List.all_flatMap, List.all_eq_true,
    List.mem_finRange, true_implies, List.all_cons, List.all_nil, Bool.and_true]
  constructor
  · intro h
    funext i
    specialize h i
    cases hx : x i <;> cases hy : y i <;> simp_all [CNF.Clause.eval_unit, Sum.elim]
  · rintro rfl i
    cases x i <;> simp_all [CNF.Clause.eval_unit, Sum.elim]

/-- An accepting rectangle contains at most one diagonal point. -/
theorem rectangle_count [Fintype R] (left right : R → Bits k → Prop)
    (cover : ∀ x, ∃ r, left r x ∧ right r x)
    (accepting : ∀ r x y, left r x → right r y → x = y) :
    2 ^ k ≤ Fintype.card R := by
  classical
  let select (x : Bits k) := Classical.choose (cover x)
  have hinj : Function.Injective select := by
    intro x y h
    apply accepting (select x) x y (Classical.choose_spec (cover x)).1
    rw [h]
    exact (Classical.choose_spec (cover y)).2
  simpa [Bits, Fintype.card_fun] using Fintype.card_le_of_injective select hinj

end Incidence.SATSummary
