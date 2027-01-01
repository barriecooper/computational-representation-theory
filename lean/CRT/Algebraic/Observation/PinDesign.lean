module

public import CRT.Algebraic.Observation.SeriesPath

/-!
# Exact read budgets inside an arbitrary weighted gap

Use `two` or `one` for an unobserved query between successive installed
pins. The proof charges the zero execution of *any* reader. The two-read
tent vanishes on every pin, so even a larger budget cannot improve it.
-/

@[expose] public section
noncomputable section
namespace Incidence.Dirichlet.Path

/-- Feasible squared error caps. Each query has its own reader. -/
def caps (p : ℕ → ℝ) (n : ℕ) (S : Set ℕ) (k v : ℕ) :=
  {r | ∃ t : Reader ℕ, t.Legal (energy p n) S k ∧ t.Good (energy p n) v r}

/-- Identity at an installed address. -/
def direct (i : ℕ) : Reader ℕ := .ask i .stop

/-- The weight on the left pin is proportional to the right distance. -/
def mix (l r : ℕ) (a b : ℝ) : Reader ℕ :=
  .ask l fun u => .ask r fun w => .stop (b/(a+b)*u + a/(a+b)*w)

/-- Parallel resistance of the two drops. -/
def parallel (a b : ℝ) := a*b/(a+b)

variable {p : ℕ → ℝ} {n l v r k : ℕ} {S : Set ℕ}

/-- No interpolation or division by a zero length is needed at a pin. -/
theorem observed (hv : v ∈ S) (hk : 1 ≤ k) : IsLeast (caps p n S k v) 0 := by
  constructor
  · exact ⟨direct v, fun _ _ => ⟨hk, by simpa [direct, Reader.reads, Reader.run] using hv⟩,
      fun x _ => by simp [direct, Reader.run]⟩
  · rintro b ⟨t, _, hg⟩
    exact (sq_nonneg _).trans (hg 0 (by simp [energy, segment]))

/-- The error left after interpolation is paid for by two drops.
Their excess over this bound is the endpoint drop's own energy. -/
theorem interpolate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u t w : ℝ)
    (h : (t-u)^2/a + (w-t)^2/b ≤ 1) :
    (b/(a+b)*u + a/(a+b)*w - t)^2 ≤ parallel a b := by
  have e : (b/(a+b)*u + a/(a+b)*w - t)^2 =
      parallel a b * ((t-u)^2/a + (w-t)^2/b - (w-u)^2/(a+b)) := by
    unfold parallel
    field_simp
    ring
  rw [e]
  exact mul_le_of_le_one_right (by unfold parallel; positivity)
    ((sub_le_self _ (by positivity)).trans h)

/-- The bracketing addresses are available and there is no interior pin. -/
structure Gap (S : Set ℕ) (n l v r : ℕ) : Prop where
  left : l ∈ S
  right : r ∈ S
  before : l < v
  after : v < r
  end_le : r ≤ n
  vacant : ∀ i ∈ S, i ≤ l ∨ r ≤ i

variable (hp : StrictMono p) (g : Gap S n l v r)

include hp g

/-- An attained lower bound against all readers, even those using more
than two observations or branching on arbitrary real predicates. -/
theorem two (hk : 2 ≤ k) :
    IsLeast (caps p n S k v) (parallel (p v-p l) (p r-p v)) := by
  have ha := sub_pos.mpr (hp g.before)
  have hb := sub_pos.mpr (hp g.after)
  constructor
  · refine ⟨mix l r (p v-p l) (p r-p v), fun x _ => ⟨hk, ?_⟩, ?_⟩
    · simp [mix, Reader.reads, Reader.run, g.left, g.right]
    · intro x hx
      apply interpolate ha hb (x l) (x v) (x r)
      exact (add_le_add (lower hp x g.before) (lower hp x g.after)).trans
        ((cut p x g.before.le g.after.le).trans_le ((part hp x g.end_le).trans hx))
  · rintro b ⟨t, ht, h⟩
    let d := parallel (p v-p l) (p r-p v)
    have hd : 0 < d := by unfold d parallel; positivity
    let z := tent p l v r 0 (Real.sqrt d) 0
    obtain ⟨peak, e⟩ := tent_spec hp g.before g.after g.end_le 0 (Real.sqrt d) 0
    have unit : energy p n z ≤ 1 := by
      rw [e, sub_zero, Real.sq_sqrt hd.le]
      apply le_of_eq
      unfold d parallel
      field_simp
      ring
    have low := h.invisible z unit (by rw [neg]; exact unit) (by
      intro i hi
      rcases g.vacant i ((ht 0 (by simp [energy, segment])).2 i hi) with a | a
      · simp [z, tent, a]
      · simp [z, tent, a])
    unfold z at low; rw [peak, Real.sq_sqrt hd.le] at low
    exact low

/-- One observation permits a one-sided ramp against the entire zero
transcript. Its unknown constant tail is essential to sharpness. -/
theorem one :
    IsLeast (caps p n S 1 v) (min (p v-p l) (p r-p v)) := by
  have ha := sub_pos.mpr (hp g.before)
  have hb := sub_pos.mpr (hp g.after)
  constructor
  · rcases le_total (p v-p l) (p r-p v) with le | le
    · rw [min_eq_left le]
      refine ⟨direct l, fun _ _ => ⟨le_rfl, by simp [direct, Reader.reads, Reader.run, g.left]⟩,
        fun x hx => ?_⟩
      have h := (lower hp x g.before).trans
        ((part hp x (g.after.le.trans g.end_le)).trans hx)
      rw [div_le_iff₀ ha, one_mul, sub_sq_comm] at h
      exact h
    · rw [min_eq_right le]
      refine ⟨direct r, fun _ _ => ⟨le_rfl, by simp [direct, Reader.reads, Reader.run, g.right]⟩,
        fun x hx => ?_⟩
      have h := (lower hp x g.after).trans ((part hp x g.end_le).trans hx)
      rw [div_le_iff₀ hb, one_mul] at h
      exact h
  · rintro b ⟨t, ht, h⟩
    obtain ⟨len, pins⟩ := ht 0 (by simp [energy, segment])
    have sides : (∀ i ∈ t.reads 0, i ≤ l) ∨ (∀ i ∈ t.reads 0, r ≤ i) := by
      generalize t.reads 0 = s at *
      match s with
      | [] => simp
      | [i] => simpa using g.vacant i (pins i (by simp))
      | _ :: _ :: _ => simp at len
    rcases sides with left | right
    · let t₀ := Real.sqrt (p v-p l)
      let z := tent p l v r 0 t₀ t₀
      obtain ⟨peak, e⟩ := tent_spec hp g.before g.after g.end_le 0 t₀ t₀
      have unit : energy p n z ≤ 1 := by
        rw [e]; simp [t₀, Real.sq_sqrt ha.le, ha.ne']
      have low := h.invisible z unit (by rw [neg]; exact unit)
        (fun i hi => by simp [z, tent, left i hi])
      unfold z at low; rw [peak] at low; unfold t₀ at low; rw [Real.sq_sqrt ha.le] at low
      exact (min_le_left _ _).trans low
    · let t₀ := Real.sqrt (p r-p v)
      let z := tent p l v r t₀ t₀ 0
      obtain ⟨peak, e⟩ := tent_spec hp g.before g.after g.end_le t₀ t₀ 0
      have unit : energy p n z ≤ 1 := by
        rw [e]; simp [t₀, Real.sq_sqrt hb.le, hb.ne']
      have low := h.invisible z unit (by rw [neg]; exact unit) (by
        intro i hi
        have ri := right i hi
        have lr := g.before.trans g.after
        simp [z, tent, ri, show ¬i ≤ l by omega])
      unfold z at low; rw [peak] at low; unfold t₀ at low; rw [Real.sq_sqrt hb.le] at low
      exact (min_le_right _ _).trans low

end Incidence.Dirichlet.Path
