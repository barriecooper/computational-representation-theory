module

public import CRT.Representations.Morphisms.AffineDegree
public import CRT.Representations.Morphisms.PortDefect
public import Mathlib.Tactic.FinCases

/-! # Ordered ternary even-parity substitutions -/

@[expose] public section
noncomputable section
namespace Incidence.RootedPorts.Parity
open Tables Tables.Affine
open scoped Classical
variable {V I k : Type} [Field k] (p : I → Fin 3 → V)

abbrev Pair := Bool → Bit
abbrev Target := Bit ⊕ Pair

def triple (a : Pair) (j : Fin 3) : Bit :=
  if j = 0 then a false else if j = 1 then a true else a false + a true

def layer {X J : Type} (a : J → Fin 3 → X) : RootedPorts (X ⊕ J) where
  arity := Sum.elim (fun _ => 0) (fun _ => 3)
  operand
    | .inl _, n => Fin.elim0 n
    | .inr i, n => .inl (a i n)
  outputCount := 0
  output := Fin.elim0

abbrev target := layer triple
abbrev Arrow := Substitution (layer p) target

def space : Submodule Bit (V → Bit) where
  carrier := {x | ∀ i, x (p i 2) = x (p i 0) + x (p i 1)}
  zero_mem' := by simp
  add_mem' := by
    intro x y h g i
    simp only [Pi.add_apply,h i,g i]
    exact add_add_add_comm _ _ _ _
  smul_mem' := by intro a x h i; simp [h i,mul_add]

def observeAt (v : V ⊕ I) : space p →ₗ[Bit] Pair :=
  LinearMap.pi fun b => (LinearMap.proj
    (v.elim id fun i => p i (if b then 1 else 0))).comp (space p).subtype

def assign (s : space p) : Arrow p where
  vertex := Sum.map s.val (fun i => observeAt p (.inr i) s)
  arity v := by cases v <;> rfl
  operand := by
    rintro (v|i) n
    · exact Fin.elim0 n
    change Fin 3 at n
    fin_cases n
    · rfl
    · rfl
    · exact congrArg Sum.inl (s.property i).symm
  count := rfl
  output := fun j => Fin.elim0 j

def read (f : Arrow p) (v : V) : Bit := (f.vertex (.inl v)).elim id (fun _ => 0)

theorem leaf (f : Arrow p) (v : V) :
    f.vertex (.inl v) = .inl (read p f v) := by
  have h := f.arity (.inl v)
  unfold read
  cases e : f.vertex (.inl v) with
  | inl => rfl
  | inr => rw [e] at h; contradiction

theorem gate (f : Arrow p) (i : I) :
    ∃ a : Pair, f.vertex (.inr i) = .inr a ∧ ∀ n, triple a n = read p f (p i n) := by
  have h := f.arity (.inr i)
  cases e : f.vertex (.inr i) with
  | inl => rw [e] at h; contradiction
  | inr a =>
    refine ⟨a,rfl,fun n => ?_⟩
    have step {w : Target} (g : w = .inr a) (u : 3 = target.arity w) :
        target.operand w (Fin.cast u n) = .inl (triple a n) := by subst w; rfl
    exact Sum.inl.inj ((step e h).symm.trans ((f.operand (.inr i) n).trans (leaf p f _)))

def decode (f : Arrow p) : space p :=
  ⟨read p f,fun i => by
    obtain ⟨a,_,h⟩ := gate p f i
    rw [← h 2,← h 0,← h 1]
    rfl⟩

theorem decode_assign (s : space p) : decode p (assign p s) = s := rfl

theorem assign_decode (f : Arrow p) : assign p (decode p f) = f := by
  have e : (assign p (decode p f)).vertex = f.vertex := by
    funext v
    cases v with
    | inl v => exact (leaf p f v).symm
    | inr i =>
      obtain ⟨a,h,t⟩ := gate p f i
      rw [h]
      apply congrArg Sum.inr
      funext b
      cases b
      · exact (t 0).symm
      · exact (t 1).symm
  generalize assign p (decode p f) = g at *
  cases f
  cases g
  cases e
  rfl

def correspondence : space p ≃ Arrow p :=
  ⟨assign p,decode p,decode_assign p,assign_decode p⟩

end Incidence.RootedPorts.Parity
