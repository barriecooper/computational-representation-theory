module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Order.Ring.Nat

@[expose] public section

namespace Incidence.WitnessBudget

open CategoryTheory

inductive Ledger
  | representation | transport | preparation

inductive Operation
  | addSub | mul | inv

abbrev Budget := Ledger → Operation → ℕ

variable {C : Type*} [Category C]

/-- A certified edge family provides the interpreted arrow and the cost of
its chosen itinerary. Several edges may interpret to the same arrow. -/
structure Interface (C : Type*) [Category C] where
  Edge : C → C → Type*
  meaning : {X Y : C} → Edge X Y → (X ⟶ Y)
  charge : {X Y : C} → Edge X Y → Budget

variable (W : Interface C)

inductive Path : C → C → Type _
  | nil (X : C) : Path X X
  | cons {X Y Z : C} : W.Edge X Y → Path Y Z → Path X Z

namespace Path
variable {W} {X Y Z T : C}

def append : {X Y Z : C} → Path W X Y → Path W Y Z → Path W X Z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e p, q => .cons e (append p q)

def meaning : {X Y : C} → Path W X Y → (X ⟶ Y)
  | _, _, .nil X => 𝟙 X
  | _, _, .cons e p => W.meaning e ≫ p.meaning

def charge : {X Y : C} → Path W X Y → Budget
  | _, _, .nil _ => 0
  | _, _, .cons e p => W.charge e + p.charge

@[simp] theorem nil_append (q : Path W X Y) : (Path.nil X).append q = q := rfl

@[simp] theorem append_nil (p : Path W X Y) : p.append (.nil Y) = p := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [append, ih]

theorem append_assoc (p : Path W X Y) (q : Path W Y Z) (r : Path W Z T) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [append, ih]

theorem meaning_append (p : Path W X Y) (q : Path W Y Z) :
    (p.append q).meaning = p.meaning ≫ q.meaning := by
  induction p with
  | nil => simp [meaning]
  | cons e p ih => simp [append, meaning, ih, Category.assoc]

theorem charge_append (p : Path W X Y) (q : Path W Y Z) :
    (p.append q).charge = p.charge + q.charge := by
  induction p with
  | nil => simp [charge]
  | cons e p ih => simp [append, charge, ih, add_assoc]

end Path

/-- Feasibility is existential over concrete paths and preserves a joint
coordinatewise budget for a single realization. -/
def Feasible {X Y : C} (f : X ⟶ Y) (b : Budget) : Prop :=
  ∃ p : Path W X Y, p.meaning = f ∧ p.charge ≤ b

theorem feasible_mono {X Y : C} {f : X ⟶ Y} {a b : Budget}
    (hab : a ≤ b) (h : Feasible W f a) : Feasible W f b := by
  obtain ⟨p, hp, ha⟩ := h
  exact ⟨p, hp, ha.trans hab⟩

theorem feasible_id (X : C) : Feasible W (𝟙 X) 0 :=
  ⟨.nil X, rfl, le_rfl⟩

theorem feasible_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {a b : Budget}
    (hf : Feasible W f a) (hg : Feasible W g b) : Feasible W (f ≫ g) (a + b) := by
  obtain ⟨p, hp, ha⟩ := hf
  obtain ⟨q, hq, hb⟩ := hg
  refine ⟨p.append q, by rw [Path.meaning_append, hp, hq], ?_⟩
  rw [Path.charge_append]
  exact add_le_add ha hb

end Incidence.WitnessBudget
