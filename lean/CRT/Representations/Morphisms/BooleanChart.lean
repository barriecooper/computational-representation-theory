module

public import CRT.Representations.Morphisms.MedianImage

/-! # Boolean observation pairs in deviation coordinates -/

@[expose] public section
noncomputable section
namespace Incidence.Tables
open Finsupp Module
open scoped Classical
variable {S I A : Type} {k : Type} [Field k]

variable {V : Type}

def majority (x y z : Bool) := (x && y) || (x && z) || (y && z)

def bit (x : S → V → Bool) (v : V) := {s | x s v = true}

def readPair (p : I → V × V) (x : S → V → Bool) (i : I) (s : S) : BitPair :=
  (x s (p i).1,x s (p i).2)

def factors (p : I → V × V) (x : S → V → Bool) (u : Observation I) : Set (Set S) :=
  {U | (u.2.1 = true ∧ U = bit x (p u.1).1) ∨ (u.2.2 = true ∧ U = bit x (p u.1).2)}

theorem boolean_chart (p : I → V × V) (x : S → V → Bool)
    (base : ∃ o, ∀ v, x o v = false)
    (closed : ∀ a b c, ∃ d, ∀ v, x d v = majority (x a v) (x b v) (x c v)) :
    Chart (readPair p x) (Set.range (bit x)) (factors p x) where
  median := by
    obtain ⟨o,h⟩ := base
    refine ⟨⟨o,?_⟩,?_⟩
    · rintro _ ⟨v,rfl⟩
      simp [bit,h]
    intro a b c
    obtain ⟨d,e⟩ := closed a b c
    refine ⟨d,?_⟩
    rintro _ ⟨v,rfl⟩
    simp [bit,e,majority,or_assoc]
  sub := by
    intro u U h
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact ⟨_,rfl⟩
  event := by
    rintro ⟨i,a,b⟩
    ext s
    change (a ≤ x s (p i).1 ∧ b ≤ x s (p i).2) ↔ _
    cases a <;> cases b <;> simp [occurs,factors,bit,or_imp,forall_and,
      show ∀ t : Bool, true ≤ t ↔ t = true by decide]
  drop := by
    rintro i ⟨a,b⟩ E h
    refine ⟨(decide (bit x (p i).1 ∈ E),decide (bit x (p i).2 ∈ E)),?_⟩
    ext U
    simp only [factors,Set.mem_ofPred_eq,decide_eq_true_eq]
    constructor
    · rintro (⟨e,rfl⟩|⟨e,rfl⟩) <;> exact e
    intro u
    rcases h u with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact Or.inl ⟨u,rfl⟩
    · exact Or.inr ⟨u,rfl⟩

structure Binary (V I : Type) where
  vars : I → V × V
  allow : I → Set BitPair

namespace Binary
variable {J : Type} (B : Binary V J)

def solutions := {a : V → Bool | ∀ j, (a (B.vars j).1,a (B.vars j).2) ∈ B.allow j}

theorem vote_pair (a b c : BitPair) :
    (majority a.1 b.1 c.1,majority a.2 b.2 c.2) ∈ ({a,b,c} : Set BitPair) := by
  revert a b c
  decide

def vote (a b c : B.solutions) : B.solutions :=
  ⟨fun v => majority (a.val v) (b.val v) (c.val v),by
    intro j
    have h : ({(a.val (B.vars j).1,a.val (B.vars j).2),
        (b.val (B.vars j).1,b.val (B.vars j).2),
        (c.val (B.vars j).1,c.val (B.vars j).2)} : Set BitPair) ⊆ B.allow j := by
      simp [Set.insert_subset_iff,a.property j,b.property j,c.property j]
    exact h (vote_pair _ _ _)⟩

def dev (o a : B.solutions) (v : V) := xor (o.val v) (a.val v)

theorem chart (p : I → V × V) (o : B.solutions) :
    Chart (readPair p (B.dev o)) (Set.range (bit (B.dev o))) (factors p (B.dev o)) := by
  apply boolean_chart
  · exact ⟨o,fun v => by simp [dev]⟩
  intro a b c
  refine ⟨B.vote a b c,fun v => ?_⟩
  exact (show ∀ w x y z : Bool, xor w (majority x y z) =
    majority (xor w x) (xor w y) (xor w z) by decide) _ _ _ _

variable (p : I → V × V) (o : B.solutions)

abbrev raw := readPair p (fun s : B.solutions => s.val)

def flip (i : I) (a : BitPair) : BitPair :=
  (xor (o.val (p i).1) a.1,xor (o.val (p i).2) a.2)

def reorient (t : I → BitPair →₀ k) := fun i => send (B.flip p o i) (t i)

theorem twice (t : I → BitPair →₀ k) :
    B.reorient p o (B.reorient p o t) = t := by
  funext i
  rw [reorient,reorient,compose]
  apply identity
  rintro ⟨a,b⟩
  simp [flip]

theorem changed (m : B.solutions →₀ k) :
    B.reorient p o (marginal (B.raw p) m) = marginal (readPair p (B.dev o)) m :=
  funext fun _ => compose _ _ _

theorem criterion [Finite V] (t : I → BitPair →₀ k) :
    t ∈ LinearMap.range (marginal (B.raw p)) ↔
      SupportedRows (readPair p (B.dev o)) (B.reorient p o t) ∧
      Matches (factors p (B.dev o)) (B.reorient p o t) := by
  rw [← (B.chart p o).image]
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨m,(B.changed p o m).symm⟩
  rintro ⟨m,e⟩
  exact ⟨m,(Function.Involutive.injective (B.twice p o))
    ((B.changed p o m).trans e)⟩

theorem rank [Finite V] : finrank k (LinearMap.range (marginal (k := k) (B.raw p))) =
    Nat.card (Keys (factors p (B.dev o))) := by
  rw [← (B.chart p o).rank (k := k)]
  have h : LinearMap.ker (marginal (k := k) (B.raw p)) =
      LinearMap.ker (marginal (readPair p (B.dev o))) := by
    ext m
    rw [LinearMap.mem_ker,LinearMap.mem_ker,← B.changed]
    have z : B.reorient p o (0 : I → BitPair →₀ k) = 0 := funext fun _ => map_zero _
    exact ⟨fun e => by rw [e,z],fun e => (Function.Involutive.injective (B.twice p o))
      (e.trans z.symm)⟩
  have a := (marginal (k := k) (B.raw p)).finrank_range_add_finrank_ker
  rw [h] at a
  exact Nat.add_right_cancel
    (a.trans (marginal (k := k) (readPair p (B.dev o))).finrank_range_add_finrank_ker.symm)

end Binary

end Incidence.Tables
