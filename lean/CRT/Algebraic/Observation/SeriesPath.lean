module

public import CRT.Algebraic.Observation.RealReader

/-!
# Series resistance as a trace identity

Use a strictly increasing resistance coordinate p. A path of n edges
uses only the prefix 0 through n of fields on the naturals. `lower`
works for arbitrary fields and `straight` realizes equality. `tent`
pastes two such pieces, with constant tails, for the recovery adversary.
-/

@[expose] public section
noncomputable section
namespace Incidence.Dirichlet.Path
open Finset AffineGraph

/-- Directed once from smaller to larger index. -/
def chain (n : ℕ) : Graph ℕ (Fin n) := ⟨fun i => i.val, fun i => i.val + 1⟩

/-- Include the left endpoint edge and exclude the right one. -/
def segment (p x : ℕ → ℝ) (i j : ℕ) :=
  ∑ k ∈ Ico i j, (x (k+1) - x k)^2 / (p (k+1) - p k)

/-- Energy on the n-edge prefix. -/
def energy (p : ℕ → ℝ) (n : ℕ) (x : ℕ → ℝ) := segment p x 0 n

/-- The prefix sum is CRT incidence energy with the physical tariff. -/
theorem graph (p : ℕ → ℝ) (n : ℕ) (x : ℕ → ℝ) :
    energy p n x = (chain n).energy (fun i => (p (i.val+1) - p i.val)⁻¹) x := by
  unfold energy segment Graph.energy pairing
  rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  change _ = _ * (x (i.val+1) - x i.val) * (x (i.val+1) - x i.val)
  ring

variable {p : ℕ → ℝ} (hp : StrictMono p) {i j n : ℕ}

/-- Reversing voltage preserves every edge charge. -/
theorem neg (p x : ℕ → ℝ) (n : ℕ) : energy p n (-x) = energy p n x := by
  unfold energy segment
  apply sum_congr rfl
  intro k _
  simp only [Pi.neg_apply]
  ring

/-- Split at an actual vertex, without duplicating an edge. -/
theorem cut (p x : ℕ → ℝ) {a b c : ℕ} (h : a ≤ b) (k : b ≤ c) :
    segment p x a b + segment p x b c = segment p x a c :=
  sum_Ico_consecutive _ h k

include hp

/-- Restricting to a subinterval can only decrease the expenditure. -/
theorem part (x : ℕ → ℝ) (hj : j ≤ n) : segment p x i j ≤ energy p n x := by
  unfold energy segment
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    exact mem_Ico.mpr ⟨Nat.zero_le _, lt_of_lt_of_le (mem_Ico.mp hk).2 hj⟩
  · intro k _ _
    exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr (hp.monotone (Nat.le_succ k)))

/-- Completing the square on each edge, then telescoping both sums,
bounds an arbitrary drop from below in energy. -/
theorem lower (x : ℕ → ℝ) (h : i < j) :
    (x j - x i)^2 / (p j - p i) ≤ segment p x i j := by
  let m := (x j - x i) / (p j - p i)
  have a : 0 < p j - p i := sub_pos.mpr (hp h)
  calc
    _ = 2*m*(x j-x i) - m^2*(p j-p i) := by dsimp [m]; field_simp; ring
    _ = ∑ k ∈ Ico i j, (2*m*(x (k+1)-x k) - m^2*(p (k+1)-p k)) := by
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_Ico_sub _ h.le, sum_Ico_sub _ h.le]
    _ ≤ _ := by
      apply sum_le_sum
      intro k _
      rw [le_div_iff₀ (sub_pos.mpr (hp (Nat.lt_succ_self k)))]
      nlinarith only [sq_nonneg ((x (k+1)-x k) - m*(p (k+1)-p k))]

/-- Affine dependence on resistance attains the two-terminal bound. -/
theorem straight (x : ℕ → ℝ) (h : i ≤ j) (a m : ℝ)
    (line : ∀ k, i ≤ k → k ≤ j → x k = a + m * p k) :
    segment p x i j = m^2 * (p j - p i) := by
  rw [← sum_Ico_sub p h, mul_sum]
  apply sum_congr rfl
  intro k hk
  obtain ⟨l,r⟩ := mem_Ico.mp hk
  rw [line k l r.le, line (k+1) (by omega) r]
  have a' := sub_pos.mpr (hp (Nat.lt_succ_self k))
  field_simp
  ring

omit hp in
/-- Constant left and right tails allow one-sided alternatives when a
reader uses only one pin. The height at v is t. -/
def tent (p : ℕ → ℝ) (l v r : ℕ) (a t b : ℝ) (k : ℕ) :=
  if k ≤ l then a else if r ≤ k then b else if k ≤ v then
    a + (t-a)/(p v-p l)*(p k-p l)
  else b + (t-b)/(p r-p v)*(p r-p k)

/-- Exact energy and peak of the clamped piecewise-linear field. -/
theorem tent_spec {l v r : ℕ} (hl : l < v) (hr : v < r) (hn : r ≤ n) (a t b : ℝ) :
    let x := tent p l v r a t b
    x v = t ∧ energy p n x = (t-a)^2 / (p v-p l) + (t-b)^2 / (p r-p v) := by
  let x := tent p l v r a t b
  have ha := sub_pos.mpr (hp hl)
  have hb := sub_pos.mpr (hp hr)
  have peak : x v = t := by
    simp only [x, tent, ite_eq_right hl.not_ge, ite_eq_right hr.not_ge, ite_eq_left le_rfl]
    field_simp
    ring
  have left := straight hp x (Nat.zero_le l) a 0 (by
    intro k _ hk; simp [x, tent, hk])
  have right := straight hp x hn b 0 (by
    intro k hk _; simp [x, tent, hk, show ¬ k ≤ l by omega])
  let m := (t-a)/(p v-p l)
  let s := (t-b)/(p r-p v)
  have up := straight hp x hl.le (a - m*p l) m (by
    intro k hk kv
    by_cases kl : k ≤ l
    · obtain rfl := le_antisymm hk kl
      simp [x, tent]
    · simp only [x, tent, ite_eq_right kl, ite_eq_right (show ¬r ≤ k by omega), ite_eq_left kv]
      dsimp [m]; ring)
  have down := straight hp x hr.le (b + s*p r) (-s) (by
    intro k vk kr
    by_cases rk : r ≤ k
    · obtain rfl := le_antisymm kr rk
      simp [x, tent, show ¬k ≤ l by omega]
    by_cases kv : k ≤ v
    · rw [le_antisymm kv vk, peak]
      dsimp [s]; field_simp; ring
    simp only [x, tent, ite_eq_right (show ¬k ≤ l by omega), ite_eq_right rk, ite_eq_right kv]
    dsimp [s]; ring)
  refine ⟨peak, ?_⟩
  change segment p x 0 n = _
  rw [← cut p x (Nat.zero_le r) hn, ← cut p x (Nat.zero_le v) hr.le,
      ← cut p x (Nat.zero_le l) hl.le, left, up, down, right]
  dsimp [m,s]
  field_simp
  ring

end Incidence.Dirichlet.Path
