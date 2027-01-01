module

public import CRT.Algebraic.Observation.GroundedRadius

/-!
# Jointly affordable information for a real-valued field

A reader gets the query before it starts. At every node it sees just one
answer. `replay` fixes both the result and the actual log, including
repeated addresses and early stops. `affordable` replaces an arbitrary
adaptive reader by a fixed list at the same worst read budget. No decoder
complexity or probability law enters this comparison.
-/

@[expose] public section

namespace Incidence.Dirichlet

/-- Well-founded branching over exact answers. A leaf may report any real.
There is no syntactic bound on the number of possible next addresses. -/
inductive Reader (V : Type)
  | stop (b : ℝ)
  | ask (i : V) (next : ℝ → Reader V)

namespace Reader

variable {V : Type}

/-- Chronological record of *every* acquisition and the estimate on halt. -/
def run : Reader V → (V → ℝ) → List (V × ℝ) × ℝ
  | .stop b, _ => ([], b)
  | .ask i k, x =>
    let result := (k (x i)).run x
    ((i, x i) :: result.1, result.2)

/-- Repeated addresses are charged each time they occur. -/
def reads (t : Reader V) (x : V → ℝ) := (t.run x).1.map Prod.fst

/-- Agreement is required only on the first run's branch. -/
theorem replay (t : Reader V) (x y : V → ℝ) (h : ∀ i ∈ t.reads x, y i = x i) :
    t.run y = t.run x := by
  induction t with
  | stop => rfl
  | ask i k ih =>
    simp only [reads, run, List.map_cons, List.forall_mem_cons] at h
    simp only [run, h.1, ih _ h.2]

/-- Both conditions apply to executions on legal fields, so infeasible
answers outside the ball need no uniform depth bound. -/
def Legal (t : Reader V) (E : (V → ℝ) → ℝ) (S : Set V) (k : ℕ) :=
  ∀ x, E x ≤ 1 → (t.reads x).length ≤ k ∧ ∀ i ∈ t.reads x, i ∈ S

/-- Single-query guarantee over the entire ball. -/
def Good (t : Reader V) (E : (V → ℝ) → ℝ) (v : V) (r : ℝ) :=
  ∀ x, E x ≤ 1 → ((t.run x).2 - x v)^2 ≤ r

/-- Opposite invisible perturbations follow the zero execution exactly. -/
theorem Good.invisible {E : (V → ℝ) → ℝ} {v : V} {r : ℝ} {t : Reader V}
    (g : t.Good E v r) (z : V → ℝ) (hp : E z ≤ 1) (hm : E (-z) ≤ 1)
    (h : ∀ i ∈ t.reads 0, z i = 0) : (z v)^2 ≤ r := by
  have p := g z hp
  have m := g (-z) hm
  rw [replay t 0 z h] at p
  rw [replay t 0 (-z) (by intro i hi; simp [h i hi]), Pi.neg_apply] at m
  exact opposite p m

noncomputable section

variable [DecidableEq V]

/-- All and only the listed values are fed to the postprocessor. -/
def mask (s : List V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x i := if i ∈ s then x i else 0
  map_add' x y := by ext i; by_cases h : i ∈ s <;> simp [h]
  map_smul' a x := by ext i; by_cases h : i ∈ s <;> simp [h]

/-- Compile a fixed decoder to actual sequential reads. The latest
value at a repeated address agrees with every earlier read of it. -/
def scan : List V → ((V → ℝ) → ℝ) → Reader V
  | [], g => .stop (g 0)
  | i :: s, g => .ask i fun b => scan s (fun z => g (Function.update z i b))

/-- The compiled chart returns the prescribed masked estimate. -/
theorem scan_run (s : List V) (g : (V → ℝ) → ℝ) (x : V → ℝ) :
    (scan s g).run x = (s.map fun i => (i, x i), g (mask s x)) := by
  induction s generalizing g with
  | nil =>
    have e : mask [] x = 0 := by ext; simp [mask]
    rw [e]; rfl
  | cons i s ih =>
    have e : Function.update (mask s x) i (x i) = mask (i :: s) x := by
      ext a
      by_cases ha : a = i
      · subst a; simp [mask]
      · simp [mask, ha]
    simp only [scan, run, ih, e, List.map_cons]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- For each proposed squared error cap, existence of a legal adaptive
reader is equivalent to a jointly affordable list whose grounded ball
satisfies that cap. Lists also cover the zero budget and redundant reads. -/
theorem affordable (D : (V → ℝ) →ₗ[ℝ] H) (S : Set V) (k : ℕ) (v : V) (r : ℝ) :
    (∃ t : Reader V, t.Legal (fun x => ‖D x‖^2) S k ∧
      t.Good (fun x => ‖D x‖^2) v r) ↔
    ∃ s : List V, s.length ≤ k ∧ (∀ i ∈ s, i ∈ S) ∧
      ∀ z : V → ℝ, ‖D z‖^2 ≤ 1 → (∀ i ∈ s, z i = 0) → (z v)^2 ≤ r := by
  constructor
  · rintro ⟨t, h, g⟩
    obtain ⟨a, b⟩ := h 0 (by simp)
    exact ⟨_, a, b, fun z hz => g.invisible z hz (by simpa using hz)⟩
  · rintro ⟨s, a, b, h⟩
    obtain ⟨u, hu⟩ := split D (mask s)
    refine ⟨scan s (fun y => u y v), ?_, ?_⟩
    · intro x _
      have e : (scan s (fun y => u y v)).reads x = s := by
        simp [reads, scan_run, Function.comp_def]
      rw [e]
      exact ⟨a, b⟩
    · intro x hx
      have e := (hu x).2
      dsimp only at e
      have rem : ‖D (x - u (mask s x))‖^2 ≤ 1 :=
        (le_add_of_nonneg_left (sq_nonneg _)).trans (e.symm.trans_le hx)
      rw [scan_run]
      change (u (mask s x) v - x v)^2 ≤ r
      rw [sub_sq_comm]
      apply h _ rem
      intro i hi
      have hi' := congrFun (hu x).1 i
      simp [mask, hi] at hi' ⊢
      exact sub_eq_zero.mpr hi'.symm

end
end Reader
end Incidence.Dirichlet
