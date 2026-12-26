module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.List.MinMax
public import CRT.Representations.Feedback.CutExchange
public import CRT.Representations.Feedback.EarGraft
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Lexicographic Prim on complete labelled graphs
Scan ordered pairs in input order. Only the cut filter changes.
The invariant compares a partial traversal plus any connecting residual
of the right size with the final traversal.
-/

@[expose] public section
namespace Incidence
namespace Prim
open ChargedRunner Join Ears
variable {I : Type} [DecidableEq I] [Fintype I]

/-- Semantic enumeration of a directed relation. -/
noncomputable def arcs (e : I → I → Prop) : Finset (I × I) := by
  classical
  exact Finset.univ.filter fun (p : I × I) => e p.1 p.2

omit [DecidableEq I] in
/-- Test membership by evaluating the relation. -/
@[simp] theorem mem_arcs (e : I → I → Prop) (p : I × I) :
    p ∈ arcs e ↔ e p.1 p.2 := by classical simp [arcs]

/-- One exact attachment inserts a single pair. -/
theorem extend (e : I → I → Prop) (i j : I) :
    arcs (fun x y => e x y ∨ x = i ∧ y = j) = insert (i,j) (arcs e) := by
  ext ⟨x,y⟩
  simp [or_comm]

omit [DecidableEq I] [Fintype I] in
private theorem connected {J : Set I} {e : I → I → Prop} (s : Schedule I J e)
    (c : I → Bool) (a : ∀ x y, e x y → c x = c y) :
    ∀ x ∈ J, ∀ y ∈ J, c x = c y := by
  induction s with
  | root => simp
  | @attach J e i j _ m _ ih =>
    specialize ih (fun x y h => a x y (.inl h))
    have k := a i j (.inr ⟨rfl,rfl⟩)
    have b : ∀ x ∈ insert j J, c i = c x := by
      rintro x (rfl|h)
      · exact k
      exact ih i m x h
    exact fun x u y v => (b x u).symm.trans (b y v)

open scoped Classical
private theorem size {J : Set I} {e : I → I → Prop} (s : Schedule I J e) :
    (arcs e).card + 1 = J.ncard := by
  induction s with
  | root i =>
    have z : arcs (I := I) (fun _ _ => False) = ∅ := by ext; simp
    simp [z]
  | @attach J e i j t m n ih =>
    have z : (i,j) ∉ arcs e := fun a => n (t.internal i j ((mem_arcs _ _).mp a)).2
    rw [extend,Finset.card_insert_of_notMem z,Set.ncard_insert_of_notMem n (Set.toFinite _),ih]

end Prim
namespace Prim
open ChargedRunner Join Ears
variable {I : Type} [DecidableEq I] [Fintype I]
/-- Benefit and penalty in that order. -/
abbrev Value := ℕ × ℕ

/-- Reverse only the second comparison. -/
def key (v : Value) : ℕ ×ₗ ℕᵒᵈ := toLex (v.1,OrderDual.toDual v.2)

/-- A weak primary improvement and conditional penalty reduction. -/
theorem compareKey (a b : Value) :
    key a ≤ key b ↔ a.1 ≤ b.1 ∧ (a.1 = b.1 → b.2 ≤ a.2) :=
  Prod.Lex.toLex_le_toLex'

variable (ids : List I) (w : I × I → Value)

/-- First maximum on the outward cut. -/
def pick (J : Finset I) :=
  ((ids ×ˢ ids).filter fun (p : I × I) => decide (p.1 ∈ J ∧ p.2 ∉ J)).argmax (key ∘ w)

/-- One graft per successful scan, with explicit fuel. -/
def grow : ℕ → Finset I → Shape I → Shape I
  | 0,_,s => s
  | k+1,J,s => match pick ids w J with
    | none => s
    | some (i,j) => grow k (insert j J) (graft i j s)

/-- Total on directed traversal links. -/
noncomputable def total (s : Shape I) := ∑ p ∈ arcs (edge s), w p

/-- Exact traversal certificate without a running-intersection assumption. -/
abbrev Built (J : Finset I) (s : Shape I) :=
  Certified (fun _ => (∅ : Set Unit)) (↑J) s

private theorem addKey (x a b : Value) (h : key a ≤ key b) :
    key (x+a) ≤ key (x+b) := by
  simp only [compareKey,Prod.fst_add,Prod.snd_add] at *
  omega

variable (full : ∀ i, i ∈ ids) (sym : ∀ i j, w (i,j) = w (j,i))
include full sym

private theorem step {J : Finset I} (m : J.Nonempty) (n : J.card < Fintype.card I) :
    ∃ i j, pick ids w J = some (i,j) ∧ i ∈ J ∧ j ∉ J ∧
      ∀ p, Cross J p → key (w p) ≤ key (w (i,j)) := by
  let xs := (ids ×ˢ ids).filter fun (p : I × I) => decide (p.1 ∈ J ∧ p.2 ∉ J)
  have mem (i j) : (i,j) ∈ xs ↔ i ∈ J ∧ j ∉ J := by simp [xs,full]
  unfold pick
  cases e : xs.argmax (key ∘ w) with
  | none =>
    obtain ⟨i,u⟩ := m
    obtain ⟨j,v⟩ := Finset.card_pos.mp (show 0 < Jᶜ.card by rw [Finset.card_compl];omega)
    have := (mem i j).mpr ⟨u,Finset.mem_compl.mp v⟩
    simp [List.argmax_eq_none.mp e] at this
  | some p =>
    obtain ⟨i,j⟩ := p
    obtain ⟨a,b,_⟩ := List.argmax_eq_some_iff.mp e
    obtain ⟨c,d⟩ := (mem i j).mp a
    refine ⟨i,j,?_,c,d,?_⟩
    · rfl
    rintro ⟨x,y⟩ (h|h)
    · exact b _ ((mem x y).mpr h)
    rw [sym x y]
    exact b _ ((mem y x).mpr h)

private theorem invariant (k : ℕ) {J : Finset I} {s : Shape I}
    (a : Built J s) (m : J.Nonempty) (n : J.card + k = Fintype.card I) :
    Built Finset.univ (grow ids w k J s) ∧
      ∀ E, Complete J E → E.card = k →
        key (total w s + ∑ p ∈ E, w p) ≤ key (total w (grow ids w k J s)) := by
  induction k generalizing J s with
  | zero =>
    have := Finset.eq_univ_of_card J (by omega)
    subst J
    refine ⟨a,fun E _ h => ?_⟩
    simp [Finset.card_eq_zero.mp h,grow]
  | succ k ih =>
    obtain ⟨i,j,e,u,v,b⟩ := step ids w full sym m (by omega)
    have z : Built (insert j J) (graft i j s) := by
      unfold Built
      rw [Finset.coe_insert]
      exact restore a u v (by simp)
    obtain ⟨ok,best⟩ := ih z (by simp) (by rw [Finset.card_insert_of_notMem v]; omega)
    rw [grow,e]
    refine ⟨ok,fun E c d => ?_⟩
    obtain ⟨p,h,l,r⟩ := exchange c v
    apply le_trans _ (best _ r (by rw [Finset.card_erase_of_mem h,d];omega))
    have eq : edge (graft i j s) = fun x y => edge s x y ∨ x = i ∧ y = j := by
      funext x y
      simp [connections,a.covers,u]
    have fresh : (i,j) ∉ arcs (edge s) := fun h =>
      v ((a.covers j).mp (ends s i j ((mem_arcs _ _).mp h)).2)
    unfold total
    rw [eq,extend,Finset.sum_insert fresh,← Finset.sum_erase_add E w h,
      ← add_assoc,add_comm (w (i,j)),add_right_comm _ (w (i,j))]
    exact addKey _ _ _ (b p l)

/-- Start at a named label and attach all others. -/
def plan (x : I) := grow ids w (Fintype.card I - 1) {x} (.tip x)

/-- Global optimum against every spanning schedule on these labels. -/
theorem optimal (x : I) :
    Built Finset.univ (plan ids w x) ∧
    ∀ e, Schedule I Set.univ e →
      key (∑ p ∈ arcs e, w p) ≤ key (total w (plan ids w x)) := by
  have pos := Fintype.card_pos_iff.mpr (Nonempty.intro x)
  have init : Built {x} (.tip x) := by
    unfold Built
    rw [Finset.coe_singleton]
    exact single _ _
  obtain ⟨a,b⟩ := invariant ids w full sym (Fintype.card I - 1) init (by simp)
    (by simp;omega)
  refine ⟨a,fun e s => ?_⟩
  have c : Complete {x} (arcs e) := fun f h i =>
    (connected s f (fun u v t => h.2 (u,v) (by simp [t])) i trivial x trivial).trans
      (h.1 x (by simp))
  have d := size s
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at d
  have z : arcs (edge (.tip x)) = ∅ := by ext; simp [edge]
  simpa only [total,z,Finset.sum_empty,zero_add,plan] using b _ c (by omega)
end Prim
end Incidence
