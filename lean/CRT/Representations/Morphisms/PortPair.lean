module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import CRT.Representations.Morphisms.PortDefect

/-! # A shared ordered pair invisible to every individual port test -/

@[expose] public section
noncomputable section
namespace Incidence.RootedPorts.SharedPair
open Tables

abbrev Nodes (C : Type) := Option Bool ⊕ C
abbrev V := Nodes Bool
abbrev W := Nodes (Bool × Bool)
abbrev leaf {C : Type} (b : Bool) : Nodes C := .inl (some b)
abbrev gate {C : Type} (c : C) : Nodes C := .inr c
abbrev root {C : Type} : Nodes C := .inl none

def diagram (C : Type) : RootedPorts (Nodes C) where
  arity := Sum.elim (fun _ => 0) (fun _ => 2)
  operand _ i := leaf (decide (i.val = 1))
  outputCount := 1
  output _ := root

abbrev P := diagram Bool

def Q : RootedPorts W where
  arity := Sum.elim (fun _ => 0) (fun _ => 2)
  operand v i := match v with
    | .inl _ => root
    | .inr p => leaf (if i.val = 1 then p.2 else p.1)
  outputCount := 1
  output _ := root

def assign (p : Bool × Bool) : Substitution P Q where
  vertex
    | .inl none => root
    | .inl (some b) => leaf (if b then p.2 else p.1)
    | .inr _ => gate p
  arity := by rintro (_|_) <;> try rfl
              rename_i x; cases x <;> rfl
  operand := by
    rintro (x|c) i
    · exact Fin.elim0 i
    · change Fin 2 at i
      fin_cases i <;> rfl
  count := rfl
  output _ := rfl

def mix (p q : Bool × Bool) : Substitution P Q →₀ ℂ :=
  Finsupp.single (assign p) (1/2) + Finsupp.single (assign q) (1/2)

def diag := mix (false,false) (true,true)
def cross := mix (false,true) (true,false)

def chooseRow (v : V) := if v = gate true then cross else diag

def exampleRows : Rows V W ℂ := fun v => rows P Q (chooseRow v) v

theorem mixed (p q : Bool × Bool) (v : V) :
    rows P Q (mix p q) v = Finsupp.single ((assign p).vertex v) (1/2) +
      Finsupp.single ((assign q).vertex v) (1/2) := by
  rw [mix,map_add,Pi.add_apply]
  simp [rows,send]

theorem consumers :
    exampleRows (gate false) =
      Finsupp.single (gate (false,false)) (1/2) + Finsupp.single (gate (true,true)) (1/2) ∧
    exampleRows (gate true) =
      Finsupp.single (gate (false,true)) (1/2) + Finsupp.single (gate (true,false)) (1/2) := by
  simp [exampleRows,chooseRow,diag,cross,mixed,assign,gate]

theorem leaves (b : Bool) :
    exampleRows (leaf b) = Finsupp.single (leaf false) (1/2) + Finsupp.single (leaf true) (1/2) ∧
    rows P Q cross (leaf b) = exampleRows (leaf b) := by
  cases b <;> simp [exampleRows,chooseRow,diag,cross,mixed,assign,gate,leaf,add_comm]

theorem unit_mass (v : V) : mass (chooseRow v) = 1 := by
  unfold chooseRow
  split <;> norm_num [diag,cross,mix,mass]

theorem support : Supported (Extends P Q) exampleRows :=
  fun v w h => rows_extend (chooseRow v) v w h

theorem arities (v : V) (w : W) (h : exampleRows v w ≠ 0) : P.arity v = Q.arity w :=
  rows_arity (chooseRow v) v w h

theorem constants : operator exampleRows (fun _ => 1) = fun _ => 1 := by
  funext v
  rw [one_row]
  exact (rows_mass (chooseRow v) v).trans (unit_mass v)

theorem at_row (x : W → ℂ) (v : V) :
    operator exampleRows x v = linearize P Q (chooseRow v) x v := by
  rw [← operator_rows,port_row,port_row]
  rfl

theorem boundary : Boundary P Q (operator exampleRows) := by
  refine ⟨rfl,fun j x => ?_⟩
  rw [at_row,linear_output (P := P) (Q := Q) _ rfl,unit_mass,one_mul]

theorem commutes : Intertwines P Q exampleRows := by
  intro n x
  funext v
  rw [at_row,span_port (b := linearize P Q (chooseRow v))
    (P := P) (Q := Q) (by
      rw [← operator_rows,span_iff]
      exact ⟨_,rfl⟩)]
  change (if h : n < P.arity v then linearize P Q (chooseRow v) x (P.operand v ⟨n,h⟩) else 0) =
    (if h : n < P.arity v then operator exampleRows x (P.operand v ⟨n,h⟩) else 0)
  split
  · rename_i h
    rw [← operator_rows,port_row,port_row]
    apply congrArg (Finsupp.linearCombination ℂ x)
    unfold chooseRow
    split
    · exact (leaves _).2
    · rfl
  · rfl

theorem passes : Tested P Q exampleRows :=
  ⟨support,fun i j => ((rows_mass (chooseRow i) i).trans (unit_mass i)).trans
    ((rows_mass (chooseRow j) j).trans (unit_mass j)).symm,commutes⟩

abbrev firstGate : V := gate false
abbrev secondGate : V := gate true
abbrev PairKey := Shared P (W := W) firstGate secondGate

theorem shared (b c : Bool) : (leaf b : V) ∈ P.bag (gate c) := by
  cases b
  · exact .inr ⟨⟨0,by change 0 < 2; decide⟩,rfl⟩
  · exact .inr ⟨⟨1,by change 1 < 2; decide⟩,rfl⟩

def slot (b : Bool) : ↥(P.bag firstGate ∩ P.bag secondGate) :=
  ⟨leaf b,shared b false,shared b true⟩

theorem overlap (v : V) : v ∈ P.bag firstGate ∩ P.bag secondGate ↔
    ∃ b, v = leaf b := by
  constructor
  · rintro ⟨rfl|⟨i,rfl⟩,h⟩
    · rcases h with h|⟨i,h⟩ <;> cases h
    · exact ⟨_,rfl⟩
  · rintro ⟨b,rfl⟩
    exact ⟨shared b false,shared b true⟩

def diagonal (x : PairKey) : ℂ := if x (slot false) = x (slot true) then 1 else 0

theorem on_choice (c : Bool) (p : Bool × Bool) :
    diagonal (key P Q firstGate secondGate (gate c) (gate p)) =
      if p.1 = p.2 then 1 else 0 := by
  have e (b : Bool) : key P Q firstGate secondGate (gate c) (gate p) (slot b) =
      (assign p).vertex (leaf b) :=
    force_eq P Q (actual P Q (assign p) (gate c)) (leaf b) (shared b c)
  rw [diagonal,e,e]
  simp [assign,leaf]

def witness : Ambient P Q ℂ →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ diagonal).comp (separator P Q firstGate secondGate)

theorem detects : witness (obstruction P Q exampleRows) = 1 := by
  rw [witness,LinearMap.comp_apply,separator_apply]
  change Finsupp.linearCombination ℂ diagonal
    (send (key P Q firstGate secondGate firstGate) (exampleRows (gate false)) -
      send (key P Q firstGate secondGate secondGate) (exampleRows (gate true))) = _
  rw [consumers.1,consumers.2,map_sub,evaluate_send,evaluate_send,map_add,map_add]
  simp only [Finsupp.linearCombination_single,Function.comp_apply,firstGate,secondGate,
    on_choice,smul_eq_mul]
  norm_num

theorem outside : ¬ InSpan P Q (operator exampleRows) := by
  intro h
  have a := detects
  rw [(obstruction_zero P Q _).mpr h,map_zero] at a
  exact zero_ne_one a

def edge (i j : V) := i = firstGate ∧ j ≠ firstGate

theorem tree : Tree P.bag edge Set.univ := by
  let S : Set V := {firstGate}
  have a : Tree P.bag edge (insert secondGate S) :=
    .attach (.root firstGate) (Set.mem_singleton _) (by decide)
      ⟨rfl,by decide⟩ (by rintro l h; obtain rfl : l = firstGate := h; exact fun _ x _ => x)
  have step (b : Bool) {T : Set V} (t : Tree P.bag edge T)
      (m : firstGate ∈ T) (n : leaf b ∉ T) : Tree P.bag edge (insert (leaf b) T) := by
    refine .attach t m n ⟨rfl,by simp [firstGate,leaf,gate]⟩ ?_
    rintro _ _ _ _ (rfl|⟨i,rfl⟩)
    · exact shared _ _
    · exact Fin.elim0 i
  have b := step false a (by simp [S]) (by simp [S,firstGate,secondGate,leaf,gate])
  have c := step true b (by simp [S]) (by simp [S,firstGate,secondGate,leaf,gate])
  let T : Set V := insert (leaf true) (insert (leaf false) (insert secondGate S))
  have u : Set.univ = insert (root : V) T := by
    ext v
    rcases v with (_|b)
    · rename_i x
      rcases x with _|(_|_) <;> simp [T,S,root,leaf]
    · cases b <;> simp [T,S,firstGate,secondGate,gate]
  rw [u]
  refine Tree.attach c (show firstGate ∈ T by simp [T,S])
    (by simp [T,S,firstGate,secondGate,root,leaf,gate]) ⟨rfl,by decide⟩ ?_
  rintro l hl _ hv (rfl|⟨i,rfl⟩)
  · rcases hv with h|⟨i,h⟩
    · subst l
      simp [T,S,firstGate,secondGate,root,leaf,gate] at hl
    · cases h
  · exact Fin.elim0 i

theorem exact_failure :
    exampleRows ∈ tests P Q ∧ Boundary P Q (operator exampleRows) ∧
      gap P Q firstGate secondGate exampleRows ≠ 0 ∧
      ¬ InSpan P Q (operator exampleRows) := by
  refine ⟨passes,boundary,?_,outside⟩
  intro z
  have a := detects
  rw [witness,LinearMap.comp_apply,separator_apply,z,map_zero] at a
  exact zero_ne_one a

end Incidence.RootedPorts.SharedPair
