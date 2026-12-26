module

public import CRT.Representations.Feedback.SectionSolve
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

/-!
# Computable join controls
Use the full product version of ColourRunner, retaining the colour at the stop.
-/

@[expose] public section
namespace Incidence.Join.Controls
open Shape ChargedRunner

abbrev Base := Option Bool
abbrev State := Base × Bool

def Q : ChargedRunner Base Unit Base ℕ where
  see := id
  step t _ := t.map fun _ => (1,none)

def P : ChargedRunner State Unit Base ℕ where
  see := Prod.fst
  step x _ := x.1.map fun _ => (1,(none,x.2))

def market : Market Bool State Base where
  project := Prod.fst
  eligible _ := true
  roots := some
  candidates i := [(some i,false),(some i,true)]
  states := [none,some false,some true].flatMap fun t => [(t,false),(t,true)]
  owner t := t.getD false
  weight x := if x.1.isSome then (if x.2 then 2 else 0) else (if x.2 then 0 else 3)

def pair := join (tip false) (tip true)

theorem valid : Valid P Q market pair := by
  constructor
  · exact ⟨fun _ => rfl,by rintro ⟨_|_,_⟩ _ <;> rfl⟩
  · rintro ⟨_|i,b⟩
    · cases b <;> decide
    · cases i <;> cases b <;> decide
  · intro t
    cases t with
    | none => exact ⟨[()],1,rfl⟩
    | some i => exact self _
  · simp [distinct,pair,nodes]
  · intro i; cases i <;> simp [nodes,pair]
  · rw [show (Set.univ : Set Bool) = insert true {false} by ext i; cases i <;> simp]
    apply Tables.Tree.attach (.root false) (Set.mem_singleton false) (by simp)
    · simp [edge,pair,root]
    · intro l h
      obtain rfl : l = false := h
      exact fun _ a _ => a

def outcome := (P.purchase market pair).map fun z => ((z.1 none).2,z.2)

def naive : Input Bool State :=
  { P.table market with price := fun _ x => market.weight x + market.weight (none,x.2) }

def wrong := (solve naive pair).map fun z => ((z.pick false).2,z.bill)

def star : Shape (Fin 3) := join (join (tip 0) (tip 1)) (tip 2)

def conflict : Input (Fin 3) Bool where
  rows i := if i = 0 then [false,true] else [i == 1]
  test _ _ a b := a == b
  price _ _ := 0

def binary : Input ℕ Bool where
  rows _ := [false,true]
  test _ _ _ _ := true
  price _ _ := 0

def fan : ℕ → Shape ℕ
  | 0 => tip 0
  | n+1 => join (fan n) (tip (n+1))

theorem linear (n : ℕ) : (run binary (fan n)).2 ≤ 4*n := by
  apply (work binary _).2.trans
  induction n with
  | zero => simp [fan,budget]
  | succ n ih =>
    rw [fan,budget,budget]
    change _ + 0 + 2*2 ≤ _
    omega

theorem unsupported : solve conflict star = none := by
  change best _ = none
  rfl

theorem reversal : outcome = some (false,3) ∧ wrong = some (true,4) := by
  decide

theorem fan_nodes (n : ℕ) : nodes (fan n) = Finset.range (n+1) ∧ distinct (fan n) := by
  induction n with
  | zero => simp [nodes,fan,distinct]
  | succ n ih =>
    simp [fan,nodes,distinct,ih.1,ih.2,Finset.range_add_one,Finset.insert_comm]

/-- Each binary word gives a different legal restriction to the fan. -/
def word (n : ℕ) (x : Fin (n+1) → Bool) (i : ℕ) :=
  if h : i < n+1 then x ⟨i,h⟩ else false

theorem many (n : ℕ) :
    (∀ x, legal binary (fan n) (word n x)) ∧
    Function.Injective (fun x => fun i : ↥(nodes (fan n)) => word n x i) ∧
    Fintype.card (Fin (n+1) → Bool) = 2^(n+1) := by
  refine ⟨?_,?_,by simp⟩
  · intro x
    constructor
    · intro i _
      cases e : word n x i <;> simp [binary]
    · intros; rfl
  · intro x y h
    funext i
    have m : i.val ∈ nodes (fan n) := by rw [(fan_nodes n).1]; exact Finset.mem_range.mpr i.isLt
    simpa [word,i.isLt] using congrFun h ⟨_,m⟩

theorem edge_support :
    (∀ j : Fin 3, j ≠ 0 → ∃ x ∈ conflict.rows 0, ∃ y ∈ conflict.rows j,
      conflict.test 0 j x y = true) := by decide

theorem bills :
    (List.map (fun b => (P.table market).price false (some false,b) +
      (P.table market).price true (some true,b)) [false,true]) = [3,4] ∧
    (List.map (fun b => naive.price false (some false,b) +
      naive.price true (some true,b)) [false,true]) = [6,4] := by decide

end Incidence.Join.Controls
