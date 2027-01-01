module

public import CRT.Algebraic.Observation.PinChart

/-!
# Eliminating private sites across a two-vertex separator

`glue` retains a single shared state on both sides. `compatible`
identifies exactly when separate minima can be used. For a concrete
network see `private_trace` and `decision`: two legal choices on the
separator give different exact recovery prices.
-/

@[expose] public section
noncomputable section
namespace Incidence.Dirichlet.Separator

/-- Once the exterior data are fixed, minimize over the independent
private coordinates first, retaining the common state s. -/
theorem glue {S U V : Type} (L : S → U → ℝ) (R : S → V → ℝ) (l r : S → ℝ)
    (left : ∀ s, IsLeast (Set.range (L s)) (l s))
    (right : ∀ s, IsLeast (Set.range (R s)) (r s)) (b : ℝ) :
    IsLeast {a | ∃ s u v, L s u + R s v = a} b ↔
    IsLeast (Set.range (fun s => l s + r s)) b := by
  have attain (s : S) : ∃ u v, L s u + R s v = l s + r s := by
    obtain ⟨u, hu⟩ := (left s).1
    obtain ⟨v, hv⟩ := (right s).1
    exact ⟨u, v, by rw [hu, hv]⟩
  have lo (s : S) (u : U) (v : V) : l s + r s ≤ L s u + R s v :=
    add_le_add ((left s).2 ⟨_, rfl⟩) ((right s).2 ⟨_, rfl⟩)
  constructor
  · intro h
    have low (s : S) : b ≤ l s + r s := h.2 ⟨s, attain s⟩
    obtain ⟨s, u, v, rfl⟩ := h.1
    exact ⟨⟨s, le_antisymm (lo s u v) (low s)⟩, by rintro _ ⟨t, rfl⟩; exact low t⟩
  · intro h
    obtain ⟨s, rfl⟩ := h.1
    refine ⟨⟨s, attain s⟩, ?_⟩
    rintro _ ⟨t, u, v, rfl⟩
    exact (h.2 ⟨t, rfl⟩).trans (lo t u v)

/-- Two private optimizations may forget the separator independently
exactly when some common state attains both lower bounds. -/
theorem compatible {S : Type} (l r : S → ℝ) (a b : ℝ)
    (hl : ∀ s, a ≤ l s) (hr : ∀ s, b ≤ r s) :
    IsLeast (Set.range (fun s => l s + r s)) (a+b) ↔ ∃ s, l s = a ∧ r s = b := by
  constructor
  · intro h
    obtain ⟨s, eq⟩ := h.1
    dsimp only at eq
    exact ⟨s, by linarith [hl s, hr s], by linarith [hl s, hr s]⟩
  · rintro ⟨s, h, k⟩
    refine ⟨⟨s, by simp [h, k]⟩, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact add_le_add (hl t) (hr t)

open AffineGraph Incidence.Dirichlet.Path

/-- Addresses 0,1 are A,B, addresses 2,3 are shared h,k and 4,5 are
private m,n. Only the listed addresses are used. -/
def network : Graph ℕ (Fin 6) := ⟨![0,4,0,1,1,5], ![4,2,3,2,5,3]⟩

/-- Conductances on A-m-h, A-k, B-h and B-n-k. -/
def full (x : ℕ → ℝ) := network.energy ![2,2,1,2,2,2] x

/-- The reduced four-cycle still has both separator values. -/
def core (a b h k : ℝ) :=
  (a-h)^2 + (a-k)^2 + 2*(b-h)^2 + (b-k)^2

/-- A six-site lift with the two private midpoints chosen optimally. -/
def lift (a b h k : ℝ) (i : ℕ) : ℝ :=
  match i with
  | 0 => a
  | 1 => b
  | 2 => h
  | 3 => k
  | 4 => (a+h)/2
  | _ => (b+k)/2

/-- Both private displacements contribute independently. -/
theorem losses (x : ℕ → ℝ) :
    full x = core (x 0) (x 1) (x 2) (x 3) +
      4*(x 4-(x 0+x 2)/2)^2 + 4*(x 5-(x 1+x 3)/2)^2 := by
  simp [full, Graph.energy, pairing, Fin.sum_univ_succ, network, Graph.deltaOver, core]
  ring

/-- Minimize on the actual joint boundary fibre. -/
theorem private_trace (a b h k : ℝ) :
    IsLeast {c | ∃ x, x 0 = a ∧ x 1 = b ∧ x 2 = h ∧ x 3 = k ∧ full x = c}
      (core a b h k) := by
  refine ⟨⟨lift a b h k, rfl, rfl, rfl, rfl, ?_⟩, ?_⟩
  · rw [losses]; simp [lift]
  · rintro _ ⟨x, rfl, rfl, rfl, rfl, rfl⟩
    rw [losses]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- Forgetting h and k jointly still charges a nonzero drop between
unequal terminals. Forgetting them in separate copies would give zero. -/
theorem terminals (a b : ℝ) :
    IsLeast {c | ∃ h k, core a b h k = c} (7/6*(a-b)^2) := by
  refine ⟨⟨(a+2*b)/3, (a+b)/2, by unfold core; ring⟩, ?_⟩
  rintro _ ⟨h,k,rfl⟩
  unfold core
  nlinarith only [sq_nonneg (3*h-a-2*b), sq_nonneg (2*k-a-b)]

/-- Feasible squared errors with A and one other site installed, query B.
A is acquired like every other observation. -/
def options (i : ℕ) :=
  {r | ∃ t : Reader ℕ, t.Legal full {0,i} 2 ∧ t.Good full 1 r}

private theorem base (x : ℕ → ℝ) (hx : full x ≤ 1) : core (x 0) (x 1) (x 2) (x 3) ≤ 1 := by
  rw [losses] at hx
  exact (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)).trans hx

private theorem adversary {i : ℕ} (x : ℕ → ℝ) (a : x 0 = 0) (b : x i = 0)
    (e : full x ≤ 1) {r : ℝ} (hr : r ∈ options i) : (x 1)^2 ≤ r := by
  obtain ⟨t, legal, good⟩ := hr
  have flip : full (-x) = full x := by
    rw [losses, losses]; simp only [Pi.neg_apply, core]; ring
  apply good.invisible x e (flip.trans_le e)
  intro j hj
  have zero : full 0 ≤ 1 := by rw [losses]; norm_num [core]
  rcases (legal 0 zero).2 j hj with h | h
  · exact h.symm ▸ a
  · exact (Set.mem_singleton_iff.mp h).symm ▸ b

/-- Reading A and h beats reading A and k, even allowing early stopping
and arbitrary postprocessing in each installation. -/
theorem decision : IsLeast (options 2) (2/5) ∧ IsLeast (options 3) (3/5) := by
  constructor
  · refine ⟨⟨(Recipe.blend 0 2 (1/5) (4/5)).reader,
      fun _ _ => ⟨le_rfl, by simp [Reader.reads, Recipe.reader, Reader.run]⟩, ?_⟩, ?_⟩
    · intro x hx
      change (1/5*x 0 + 4/5*x 2 - x 1)^2 ≤ _
      have h := base x hx
      unfold core at h
      nlinarith only [h, sq_nonneg (2*x 3-x 0-x 1), sq_nonneg (x 0-x 2)]
    · intro r hr
      let t := Real.sqrt (2/5)
      have ht : t^2 = 2/5 := Real.sq_sqrt (by norm_num)
      have e : full (lift 0 t 0 (t/2)) ≤ 1 := by
        rw [losses]; simp [lift, core]; nlinarith
      exact ht.symm.trans_le (adversary _ rfl rfl e hr)
  · refine ⟨⟨(Recipe.blend 0 3 (2/5) (3/5)).reader,
      fun _ _ => ⟨le_rfl, by simp [Reader.reads, Recipe.reader, Reader.run]⟩, ?_⟩, ?_⟩
    · intro x hx
      change (2/5*x 0 + 3/5*x 3 - x 1)^2 ≤ _
      have h := base x hx
      unfold core at h
      nlinarith only [h, sq_nonneg (3*x 2-x 0-2*x 1), sq_nonneg (x 0-x 3)]
    · intro r hr
      let t := Real.sqrt (3/5)
      have ht : t^2 = 3/5 := Real.sq_sqrt (by norm_num)
      have e : full (lift 0 t (2*t/3) 0) ≤ 1 := by
        rw [losses]; simp [lift, core]; nlinarith
      exact ht.symm.trans_le (adversary _ rfl rfl e hr)

end Incidence.Dirichlet.Separator

namespace Incidence.Dirichlet

/-- Simulate each new legal field by an old legal one matching all
installed values and the query. The old log then proves legality on
the new field too, without assuming the reader is nonadaptive. -/
theorem Reader.simulate {V : Type} {E F : (V → ℝ) → ℝ} {S : Set V}
    {v : V} {k : ℕ} {b : ℝ} {t : Reader V}
    (same : ∀ y, F y ≤ 1 → ∃ x, E x ≤ 1 ∧ x v = y v ∧ ∀ i ∈ S, y i = x i)
    (legal : t.Legal E S k) (good : t.Good E v b) :
    t.Legal F S k ∧ t.Good F v b := by
  have info (y : V → ℝ) (hy : F y ≤ 1) :
      ((t.reads y).length ≤ k ∧ ∀ i ∈ t.reads y, i ∈ S) ∧
      ((t.run y).2 - y v)^2 ≤ b := by
    obtain ⟨x, hx, hv, eq⟩ := same y hy
    have tr := t.replay x y (fun i hi => eq i ((legal x hx).2 i hi))
    unfold Reader.reads
    rw [tr, ← hv]
    exact ⟨legal x hx, good x hx⟩
  exact ⟨fun y h => (info y h).1, fun y h => (info y h).2⟩

namespace Separator

/-- Keep the same address space while forgetting both private values.
Probes at those addresses no longer represent the original network. -/
def reduced (x : ℕ → ℝ) := core (x 0) (x 1) (x 2) (x 3)

/-- The joint reduction transfers every adaptive budget and guarantee,
provided *both* installation and target lie on the retained interface. -/
theorem interface (S : Set ℕ) (v k : ℕ) (b : ℝ) (t : Reader ℕ)
    (hs : ∀ i ∈ S, i < 4) (hv : v < 4) :
    (t.Legal full S k ∧ t.Good full v b) ↔
    (t.Legal reduced S k ∧ t.Good reduced v b) := by
  constructor
  · rintro ⟨a,g⟩
    refine Reader.simulate ?_ a g
    intro y hy
    let z := lift (y 0) (y 1) (y 2) (y 3)
    have keep (i : ℕ) (h : i < 4) : z i = y i := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    refine ⟨z, ?_, keep v hv, fun i hi => (keep i (hs i hi)).symm⟩
    rw [losses]
    simpa [z, lift, reduced] using hy
  · rintro ⟨a,g⟩
    exact Reader.simulate (fun y hy => ⟨y, base y hy, rfl, fun _ _ => rfl⟩) a g

end Separator
end Incidence.Dirichlet
