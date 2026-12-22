module

public import CRT.Algebraic.Deformation.SectionTransport
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # A square-zero pencil whose restrictions split element by element -/

@[expose] public section
noncomputable section
namespace Incidence.Extension.Pencil
open LinearMap

/-- Coordinates x, y, z, u, v, t in that order. -/
abbrev Space := Fin 6 → ℂ

/-- Read the quotient coordinate t. -/
def π : Space →ₗ[ℂ] ℂ := proj 5

/-- Write x and y+t into the two output coordinates. -/
def P : Module.End ℂ Space where
  toFun x := ![0,0,0,x 0,x 1 + x 5,0]
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp [mul_add]

/-- Write y and z into the two output coordinates. -/
def Q : Module.End ℂ Space where
  toFun x := ![0,0,0,x 1,x 2,0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

/-- Order the pencil generators with P first. -/
def op : Bool → Module.End ℂ Space
  | false => P
  | true => Q

/-- Couple each generator to the zero quotient endomorphism. -/
def pair (i : Bool) : Pair ℂ Space ℂ := (op i,0)

/-- Both generators land in the projection kernel. -/
theorem kills (i : Bool) (x : Space) : π (op i x) = 0 := by cases i <;> rfl

/-- Every product of two generators vanishes. -/
theorem square_zero (i j : Bool) (x : Space) : op i (op j x) = 0 := by
  cases i <;> cases j <;> ext k <;> fin_cases k <;> simp [op,P,Q]


/-- Every paired expression uses the same scalar on the quotient. -/
theorem normal (g : Pair ℂ Space ℂ) (h : g ∈ Algebra.adjoin ℂ (Set.range pair)) :
    ∃ c a b : ℂ, (∀ x, g.1 x = c • x + a • P x + b • Q x) ∧
      ∀ t, g.2 t = c * t := by
  induction h using Algebra.adjoin_induction with
  | mem _ m =>
    obtain ⟨i,rfl⟩ := m
    cases i
    · exact ⟨0,1,0,by simp [pair,op]⟩
    · exact ⟨0,0,1,by simp [pair,op]⟩
  | algebraMap c =>
    refine ⟨c,0,0,fun x => ?_,fun _ => rfl⟩
    change c • x = _
    simp
  | add g k _ _ hg hk =>
    obtain ⟨c,a,b,u,v⟩ := hg
    obtain ⟨d,e,f,r,s⟩ := hk
    refine ⟨c+d,a+e,b+f,fun x => ?_,fun t => ?_⟩
    · change g.1 x + k.1 x = _
      rw [u,r,add_smul,add_smul,add_smul]
      abel
    · change g.2 t + k.2 t = _
      rw [v,s,add_mul]
  | mul g k _ _ hg hk =>
    obtain ⟨c,a,b,u,v⟩ := hg
    obtain ⟨d,e,f,r,s⟩ := hk
    refine ⟨c*d,c*e+a*d,c*f+b*d,fun x => ?_,fun t => ?_⟩
    · change g.1 (k.1 x) = _
      have pp : P (P x) = 0 := square_zero false false x
      have pq : P (Q x) = 0 := square_zero false true x
      have qp : Q (P x) = 0 := square_zero true false x
      have qq : Q (Q x) = 0 := square_zero true true x
      simp only [u,r,map_add,map_smul,pp,pq,qp,qq,smul_zero,add_zero,smul_add,
        add_smul,mul_smul]
      abel
    · change g.2 (k.2 t) = _
      rw [v,s,mul_assoc]

/-- For b nonzero cancel the second row with z. On the P-axis use y.
This includes a=b=0 and a=0 separately without dividing by a. -/
def vector (a b : ℂ) : Space :=
  if b = 0 then ![0,-1,0,0,0,1] else ![0,0,-a/b,0,0,1]

/-- The selected vector lifts the quotient unit. -/
theorem unit (a b : ℂ) : π (vector a b) = 1 := by unfold vector; split <;> rfl

/-- The selected lift solves its pencil equation. -/
theorem annihilate (a b : ℂ) : a • P (vector a b) + b • Q (vector a b) = 0 := by
  by_cases h : b = 0
  · subst b
    ext i
    fin_cases i <;> simp [P,Q,vector]
  · ext i
    fin_cases i <;> simp [P,Q,vector,h]
    field_simp
    ring

/-- Each generated expression has a section of its own. -/
theorem separate : Separate π pair := by
  intro g h
  obtain ⟨c,a,b,u,v⟩ := normal g h
  let s := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (vector a b)
  refine ⟨s,fun q => ?_,fun q => ?_⟩
  · change π (q • vector a b) = q
    rw [map_smul,unit,smul_eq_mul,mul_one]
  · have act : g.1 (vector a b) = c • vector a b := by rw [u,add_assoc,annihilate,add_zero]
    change g.1 (q • vector a b) = g.2 q • vector a b
    rw [map_smul,act,v,smul_smul,mul_comm]

/-- Subtracting Q's u-row from P's v-row detects the quotient identically. -/
theorem certificate (x : Space) : P x 4 - Q x 3 = π x := by
  change x 1 + x 5 - x 1 = x 5
  abel

/-- The row certificate excludes a common section. -/
theorem nonsplit : ¬ Common π pair := by
  rintro ⟨s,r,c⟩
  have p : P (s 1) = 0 := (c false 1).trans (map_zero s)
  have q : Q (s 1) = 0 := (c true 1).trans (map_zero s)
  have h := certificate (s 1)
  rw [p,q,r] at h
  simp at h

end Incidence.Extension.Pencil
