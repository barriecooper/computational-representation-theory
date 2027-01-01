module

public import CRT.Algebraic.Observation.PinDesign

/-!
# Where to install a limited number of sensors

`reach` is a threshold recurrence with a remaining gap count. `placement`
compares it with one installation made before all queries and reader
guarantees on actual runs. `transport` tests a series subdivision at an
old query. Changing which sites may be queried is outside that theorem.
-/

@[expose] public section
noncomputable section
namespace Incidence.Dirichlet.Path

/-- Interior price for a positive read budget. -/
def price (k : ℕ) (a b : ℝ) := if k = 1 then min a b else parallel a b

variable {p : ℕ → ℝ} {n i j v k d : ℕ} {S T : Set ℕ} {b : ℝ}

private theorem levels {a : ℝ} (h : IsLeast (caps p n S k v) a) :
    b ∈ caps p n S k v ↔ a ≤ b := by
  refine ⟨fun hb => h.2 hb, fun hab => ?_⟩
  obtain ⟨t, ht, e⟩ := h.1
  exact ⟨t, ht, fun x hx => (e x hx).trans hab⟩

/-- Every larger error cap is feasible, with the same chart. -/
theorem threshold (hp : StrictMono p) (hk : 1 ≤ k) (g : Gap S n i v j) :
    b ∈ caps p n S k v ↔ price k (p v-p i) (p j-p v) ≤ b := by
  unfold price
  split
  · subst k
    exact levels (one hp g)
  · exact levels (two hp g (by omega))

/-- Series refinement preserves all caps at an old interior query if
the resistance coordinates there and at the pins are translated together. -/
theorem transport (hp : StrictMono p) (hk : 1 ≤ k) (g : Gap S n i v j)
    {q : ℕ → ℝ} (hq : StrictMono q) {e : ℕ → ℕ} (he : StrictMono e)
    (c : ℝ) (h : ∀ t, t ≤ n → q (e t) = p t + c) :
    caps q (e n) (e '' S) k (e v) = caps p n S k v := by
  have a := g.before
  have z := g.after
  have r := g.end_le
  have g' : Gap (e '' S) (e n) (e i) (e v) (e j) := by
    refine ⟨⟨_, g.left, rfl⟩, ⟨_, g.right, rfl⟩, he a, he z, he.monotone r, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (g.vacant t ht).imp (fun a => he.monotone a) (fun a => he.monotone a)
  ext b
  rw [threshold hq hk g', threshold hp hk g, h i (by omega), h v (by omega), h j r,
    add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

/-- Sorted placement from i to n with at most d gaps (d+1 installed
sites). Any increasing endpoint list is obtained by these constructors. -/
inductive Layout (n : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | last (d : ℕ) : Layout n d n {n}
  | step {i j d : ℕ} {S : Set ℕ} (lt : i < j) (tail : Layout n d j S) :
      Layout n (d+1) i (insert i S)

/-- Each tail contains its start, and has no sites before it. -/
theorem Layout.bounds (h : Layout n d i S) : i ∈ S ∧ ∀ t ∈ S, i ≤ t ∧ t ≤ n := by
  induction h with
  | last => simp
  | @step i j d S lt _ ih =>
    refine ⟨Set.mem_insert _ _, ?_⟩
    have a := ih.2 j ih.1
    rintro t (rfl | ht)
    · omega
    · have := ih.2 t ht
      omega

/-- A feasible gap needs to pass only the interior query tests. -/
def allowed (p : ℕ → ℝ) (k : ℕ) (b : ℝ) (i j : ℕ) :=
  ∀ v, i < v → v < j → price k (p v-p i) (p j-p v) ≤ b

/-- With d+1 gaps left, keep any feasible successor j and recurse with
d. The successful successor choices reconstruct a sorted layout. -/
def reach (p : ℕ → ℝ) (n k : ℕ) (b : ℝ) : ℕ → ℕ → Prop
  | 0, i => i = n
  | m+1, i => i = n ∨ ∃ j, i < j ∧ j ≤ n ∧ allowed p k b i j ∧ reach p n k b m j

/-- A different legal reader may be used for each query in the suffix. -/
def serves (p : ℕ → ℝ) (n k : ℕ) (b : ℝ) (i : ℕ) (S : Set ℕ) :=
  ∀ v, i ≤ v → v ≤ n → b ∈ caps p n S k v

private theorem necessary (hp : StrictMono p) (hk : 1 ≤ k) (lay : Layout n d i S)
    (same : ∀ t, i ≤ t → (t ∈ T ↔ t ∈ S)) (ok : serves p n k b i T) :
    reach p n k b d i := by
  induction lay with
  | last d => cases d <;> simp [reach]
  | @step i j d S lt tail ih =>
    obtain ⟨hj, bound⟩ := tail.bounds
    have jn := (bound j hj).2
    refine Or.inr ⟨j, lt, jn, ?_, ih ?_ (fun v h => ok v (by omega))⟩
    · intro v iv vj
      have gap : Gap T n i v j := by
        refine ⟨(same i le_rfl).mpr (by simp), (same j lt.le).mpr (by simp [hj]),
          iv, vj, jn, ?_⟩
        intro t ht
        by_cases h : t ≤ i
        · exact Or.inl h
        rcases (same t (by omega)).mp ht with eq | mem
        · exact Or.inl eq.le
        · exact Or.inr (bound t mem).1
      exact (threshold hp hk gap).mp (ok v iv.le (by omega))
    · intro t ht
      rw [same t (by omega)]
      simp [show t ≠ i by omega]

/-- Exact design test. The backward direction rules out all adaptive
readers on any competing layout. The forward direction constructs one
common placement and the legal per-query witnesses. -/
theorem placement (hp : StrictMono p) (hk : 1 ≤ k) (hb : 0 ≤ b) :
    reach p n k b d i ↔ ∃ S, Layout n d i S ∧ serves p n k b i S := by
  refine ⟨?_, fun ⟨_, lay, ok⟩ => necessary hp hk lay (fun _ _ => Iff.rfl) ok⟩
  have endCase (m : ℕ) : ∃ S, Layout n m n S ∧ serves p n k b n S := by
    refine ⟨_, .last m, fun v a z => (levels (observed ?_ hk)).mpr hb⟩
    exact Set.mem_singleton_iff.mpr (by omega)
  induction d generalizing i with
  | zero =>
    intro h
    change i = n at h
    subst i; exact endCase _
  | succ d ih =>
    rintro (rfl | ⟨j, lt, jn, allowed', tail⟩)
    · exact endCase _
    obtain ⟨S, lay, ok⟩ := ih tail
    obtain ⟨hj, bound⟩ := lay.bounds
    refine ⟨_, .step lt lay, ?_⟩
    intro v iv vn
    rcases iv.eq_or_lt with rfl | iv
    · exact (levels (observed (Set.mem_insert _ _) hk)).mpr hb
    rcases lt_or_ge v j with vj | jv
    · have gap : Gap (insert i S) n i v j :=
        ⟨by simp, by simp [hj], iv, vj, jn, by
          rintro t (rfl | mem)
          · exact Or.inl le_rfl
          · exact Or.inr (bound t mem).1⟩
      exact (threshold hp hk gap).mpr (allowed' v iv vj)
    · obtain ⟨t, ht, g⟩ := ok v jv vn
      exact ⟨t, fun x hx => ⟨(ht x hx).1, fun y hy =>
        Set.mem_insert_of_mem _ ((ht x hx).2 y hy)⟩, g⟩

end Incidence.Dirichlet.Path
