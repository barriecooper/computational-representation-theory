module

public import CRT.Algebraic.Affine.Graph

@[expose] public section

namespace Incidence.AffineSummary

/-- The ordered edge record contains range-checked endpoints. -/
structure Edge (n : Nat) where
  source : Fin n
  target : Fin n
  label : Bool
  deriving Repr

structure Slot (n : Nat) where
  root : Fin n
  offset : Bool
  deriving Repr, DecidableEq

abbrev State (n : Nat) := Vector (Slot n) n

def Holds (e : Edge n) (x : Fin n → Bool) : Prop :=
  (x e.source ^^ x e.target) = e.label

def Fits (p : Fin n → Slot k) (x : Fin n → Bool) : Prop :=
  ∃ seed : Fin k → Bool, ∀ v, x v = (seed (p v).root ^^ (p v).offset)

def initial (n : Nat) : State n := Vector.ofFn fun v => ⟨v, false⟩

def mergeSlot (keep discard : Fin n) (shift : Bool) (p : Slot n) : Slot n :=
  if p.root = discard then ⟨keep, shift ^^ p.offset⟩ else p

def shiftFor (a b label : Bool) : Bool := (a ^^ b) ^^ label

private theorem cancel_seed (s a b : Bool) :
    ((s ^^ a) ^^ (s ^^ b)) = (a ^^ b) := by
  cases s <;> cases a <;> cases b <;> decide

private theorem aligned_iff (s t a b c : Bool) :
    ((s ^^ a) ^^ (t ^^ b)) = c ↔ t = (s ^^ shiftFor a b c) := by
  cases s <;> cases t <;> cases a <;> cases b <;> cases c <;> decide

/-- The second result counts actual full-vector scans in this step. -/
def step (s : State n) (e : Edge n) : Option (State n) × Nat :=
  let a := s[e.source.val]
  let b := s[e.target.val]
  if a.root = b.root then
    (if (a.offset ^^ b.offset) = e.label then some s else none, 0)
  else
    (some (s.map (mergeSlot a.root b.root (shiftFor a.offset b.offset e.label))), 1)

structure Work where
  checks : Nat
  scans : Nat
  deriving Repr

def run (s : State n) : List (Edge n) → Option (State n) × Work
  | [] => (some s, ⟨0, 0⟩)
  | e :: es =>
    let next := step s e
    match next.1 with
    | none => (none, ⟨1, next.2⟩)
    | some t =>
      let rest := run t es
      (rest.1, ⟨rest.2.checks + 1, next.2 + rest.2.scans⟩)

def accepts (p : Option (State n)) (x : Fin n → Bool) : Prop :=
  ∃ s, p = some s ∧ Fits (fun v => s[v.val]) x

theorem step_spec (s : State n) (e : Edge n) (x : Fin n → Bool) :
    accepts (step s e).1 x ↔ Fits (fun v => s[v.val]) x ∧ Holds e x := by
  let a := s[e.source.val]
  let b := s[e.target.val]
  change accepts (step s e).1 x ↔ _
  by_cases he : a.root = b.root
  · have constraint (seed : Fin n → Bool)
        (h : ∀ v : Fin n, x v = (seed s[v.val].root ^^ s[v.val].offset)) :
        Holds e x ↔ (a.offset ^^ b.offset) = e.label := by
      unfold Holds
      rw [h e.source, h e.target]
      change ((seed a.root ^^ a.offset) ^^ (seed b.root ^^ b.offset)) = e.label ↔ _
      rw [← he, cancel_seed]
    simp only [step, show s[e.source.val].root = s[e.target.val].root from he, ite_true]
    change accepts (if (a.offset ^^ b.offset) = e.label then some s else none) x ↔ _
    split
    · rename_i h
      constructor
      · rintro ⟨_, hs, seed, hf⟩
        cases Option.some.inj hs
        exact ⟨⟨seed, hf⟩, (constraint seed hf).mpr h⟩
      · exact fun ⟨h, _⟩ => ⟨s, rfl, h⟩
    · rename_i h
      constructor
      · rintro ⟨_, hs, _⟩
        cases hs
      · rintro ⟨⟨seed, hf⟩, hh⟩
        exact False.elim (h ((constraint seed hf).mp hh))
  · let d := shiftFor a.offset b.offset e.label
    let t := s.map (mergeSlot a.root b.root d)
    have hs : (step s e).1 = some t := by
      simp [step, t, d, a, b, he]
    have ht (v : Fin n) : t[v.val] = mergeSlot a.root b.root d s[v.val] := by
      simp [t]
    rw [hs]
    constructor
    · rintro ⟨_, h, seed, hf⟩
      cases Option.some.inj h
      let old : Fin n → Bool := fun j => if j = b.root then seed a.root ^^ d else seed j
      have hold (v : Fin n) : x v = (old s[v.val].root ^^ s[v.val].offset) := by
        have hv := hf v
        change x v = (seed t[v.val].root ^^ t[v.val].offset) at hv
        rw [hv, ht v]
        by_cases hv : s[v.val].root = b.root
        · simp [old, mergeSlot, hv]
        · simp [old, mergeSlot, hv]
      refine ⟨⟨old, hold⟩, ?_⟩
      unfold Holds
      rw [hold e.source, hold e.target]
      change ((old a.root ^^ a.offset) ^^ (old b.root ^^ b.offset)) = e.label
      apply (aligned_iff _ _ _ _ _).mpr
      simp [old, he, d]
    · rintro ⟨⟨seed, hf⟩, hh⟩
      have hAlign : seed b.root = (seed a.root ^^ d) := by
        unfold Holds at hh
        rw [hf e.source, hf e.target] at hh
        exact (aligned_iff _ _ _ _ _).mp hh
      refine ⟨t, rfl, seed, fun v => ?_⟩
      change x v = (seed t[v.val].root ^^ t[v.val].offset)
      rw [ht v, hf v]
      by_cases hv : s[v.val].root = b.root
      · simp [mergeSlot, hv, hAlign]
      · simp [mergeSlot, hv]

theorem run_spec (es : List (Edge n)) (s : State n) (x : Fin n → Bool) :
    accepts (run s es).1 x ↔ Fits (fun v => s[v.val]) x ∧ ∀ e ∈ es, Holds e x := by
  induction es generalizing s with
  | nil =>
    simp [run, accepts]
  | cons e es ih =>
    have hs := step_spec s e x
    cases h : (step s e).1 with
    | none =>
      simp only [run, h]
      rw [h] at hs
      constructor
      · rintro ⟨_, he, _⟩
        cases he
      · intro ⟨hf, ha⟩
        exact (hs.mpr ⟨hf, ha e (by simp)⟩)
    | some t =>
      simp only [run, h]
      rw [h] at hs
      have ht : accepts (some t) x ↔ Fits (fun v => t[v.val]) x := by simp [accepts]
      rw [ht] at hs
      rw [ih, hs]
      simp only [List.forall_mem_cons, and_assoc]

def solve (es : List (Edge n)) : Option (State n) × Work := run (initial n) es

theorem solve_spec (es : List (Edge n)) (x : Fin n → Bool) :
    accepts (solve es).1 x ↔ ∀ e ∈ es, Holds e x := by
  rw [solve, run_spec]
  exact ⟨And.right, fun h => ⟨⟨x, fun v => by simp [initial]⟩, h⟩⟩

theorem scans_le (es : List (Edge n)) (s : State n) : (run s es).2.scans ≤ es.length := by
  induction es generalizing s with
  | nil => simp [run]
  | cons e es ih =>
    have hs : (step s e).2 ≤ 1 := by simp only [step]; split <;> (try split) <;> simp
    cases h : (step s e).1 with
    | none => simp only [run, h, List.length_cons]; omega
    | some t =>
      have ht := ih t
      simp only [run, h, List.length_cons]
      omega

theorem checks_le (es : List (Edge n)) (s : State n) : (run s es).2.checks ≤ es.length := by
  induction es generalizing s with
  | nil => simp [run]
  | cons e es ih =>
    cases h : (step s e).1 with
    | none => simp [run, h]
    | some t => simpa [run, h] using ih t

/-- Full-vector materializations include the initial records and every copied slot. -/
def Work.records (w : Work) (n : Nat) : Nat := n + n * w.scans

theorem solve_record_bound (es : List (Edge n)) :
    (solve es).2.records n ≤ n + n * es.length :=
  Nat.add_le_add_left (Nat.mul_le_mul_left n (scans_le es (initial n))) n

#print axioms solve_spec
#print axioms scans_le

end Incidence.AffineSummary
