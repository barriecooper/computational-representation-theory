module

public import CRT.Algebraic.Observation.PairedAssembly

/-!
# Fractional coupling of two active spectra

A partial plan has nonnegative entries, both marginal masses bounded
by one per direction and total mass at least n − h. The reversed tail
minimises the price for any two nonnegative decreasing profiles.
`partialLower` is the identical-profile version for squared response energy.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure
open Finset
variable {n h : ℕ}

/-- Total cost of the reversing assignment on the final n − h directions.
Each pair contributes twice when its two directions are distinct. -/
def pairSum (h : ℕ) (s : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, if h ≤ i.val then s i * s (flipAt h i) else 0

private theorem countTail (m : ℕ) :
    (∑ i : Fin n, if m ≤ i.val then (1 : ℝ) else 0) = ↑(n-m) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if m ≤ k then (1 : ℝ) else 0),← sum_filter]
  have eq : (range n).filter (fun k => m ≤ k) = Ico m n := by
    ext
    simp [and_comm]
  simp [eq]

private theorem corner {W : Fin n → Fin n → ℝ}
    (pos : ∀ i j, 0 ≤ W i j) (row : ∀ i, ∑ j, W i j ≤ 1)
    (col : ∀ j, ∑ i, W i j ≤ 1) (mass : (n:ℝ) - h ≤ ∑ i, ∑ j, W i j)
    (u v : Fin n) :
    (∑ i : Fin n, if h ≤ i.val ∧ i ≤ u ∧ flipAt h i ≤ v then (1 : ℝ) else 0) ≤
    ∑ i, ∑ j, if i ≤ u ∧ j ≤ v then W i j else 0 := by
  have upper : ∑ i, ∑ j, W i j ≤
      (∑ i, ∑ j, if i ≤ u ∧ j ≤ v then W i j else 0) +
      (∑ i, ∑ j, if u.val+1 ≤ i.val then W i j else 0) +
      (∑ i, ∑ j, if v.val+1 ≤ j.val then W i j else 0) := by
    simp only [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have := pos i j
    split_ifs <;> first | linarith | omega
  have r : (∑ i, ∑ j, if u.val+1 ≤ i.val then W i j else 0) ≤
      ((n - (u.val+1) : ℕ) : ℝ) := by
    rw [← countTail]
    apply sum_le_sum
    intro i _
    split
    · simp [*]
    · simp [*]
  have c : (∑ i, ∑ j, if v.val+1 ≤ j.val then W i j else 0) ≤
      ((n - (v.val+1) : ℕ) : ℝ) := by
    rw [sum_comm,← countTail]
    apply sum_le_sum
    intro j _
    split
    · simp [*]
    · simp [*]
  have eq (i : Fin n) : (h ≤ i.val ∧ i ≤ u ∧ flipAt h i ≤ v) ↔
      n+h-1-v.val ≤ i.val ∧ i.val < u.val+1 := by
    by_cases a : h ≤ i.val
    · have := (tail a).2
      omega
    · omega
  simp_rw [eq]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    if n+h-1-v.val ≤ i ∧ i < u.val+1 then (1 : ℝ) else 0),← sum_filter]
  have ints : (range n).filter (fun i => n+h-1-v.val ≤ i ∧ i < u.val+1) =
      Ico (n+h-1-v.val) (u.val+1) := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [ints,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
  by_cases z : u.val+1 ≤ n+h-1-v.val
  · rw [Nat.sub_eq_zero_of_le z,Nat.cast_zero]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => by split; apply pos; exact le_rfl
  rw [Nat.cast_sub (by omega : n+h-1-v.val ≤ u.val+1),
    Nat.cast_sub (by omega : v.val ≤ n+h-1),Nat.cast_sub (by omega : 1 ≤ n+h)]
  rw [Nat.cast_sub (by omega : u.val+1 ≤ n)] at r
  rw [Nat.cast_sub (by omega : v.val+1 ≤ n)] at c
  push_cast at r c ⊢
  linarith

/-- Every reversed pair forces an occupied cell of at least its price.
This uses the same marginal capacities as the additive comparison. -/
theorem partialBottleneck {s t : Fin n → ℝ}
    (p : ∀ i, 0 ≤ s i) (m : Antitone s) (r : ∀ j, 0 ≤ t j) (a : Antitone t)
    (W : Fin n → Fin n → ℝ) (pos : ∀ i j, 0 ≤ W i j)
    (row : ∀ i, ∑ j, W i j ≤ 1) (col : ∀ j, ∑ i, W i j ≤ 1)
    (mass : (n:ℝ) - h ≤ ∑ i, ∑ j, W i j) {u : Fin n} (hu : h ≤ u.val) :
    ∃ i j, 0 < W i j ∧ s u * t (flipAt h u) ≤ s i * t j := by
  have c := corner pos row col mass u (flipAt h u)
  have one : (1 : ℝ) ≤ ∑ i, ∑ j, if i ≤ u ∧ j ≤ flipAt h u then W i j else 0 := by
    refine le_trans ?_ c
    simpa [hu] using single_le_sum (f := fun i : Fin n =>
      if h ≤ i.val ∧ i ≤ u ∧ flipAt h i ≤ flipAt h u then (1 : ℝ) else 0)
      (fun _ _ => by split <;> simp) (mem_univ u)
  by_contra! bad
  have z : (∑ i, ∑ j, if i ≤ u ∧ j ≤ flipAt h u then W i j else 0) ≤ 0 := by
    apply sum_nonpos
    intro i _
    apply sum_nonpos
    intro j _
    split
    · next e =>
        exact le_of_not_gt fun g => (bad i j g).not_ge
          (mul_le_mul (m e.1) (a e.2) (r _) (p _))
    · exact le_rfl
  exact one_pos.not_ge (one.trans z)

private theorem layer {s : Fin n → ℝ} (p : ∀ i, 0 ≤ s i) (m : Antitone s) :
    ∃ w : Fin n → ℝ, (∀ u, 0 ≤ w u) ∧
      ∀ i : Fin n, s i = ∑ u, if i ≤ u then w u else 0 := by
  let f (k : ℕ) := if z : k < n then s ⟨k,z⟩ else 0
  refine ⟨fun u => f u.val - f (u.val+1),fun u => ?_,fun i => ?_⟩
  · apply sub_nonneg.mpr
    unfold f
    rw [dite_eq_left u.isLt]
    split
    · apply m
      exact Nat.le_succ _
    · apply p
  · simp only [Fin.le_def]
    rw [Fin.sum_univ_eq_sum_range (fun k => if i.val ≤ k then f k - f (k+1) else 0),
      ← sum_filter]
    have eq : (range n).filter (fun k => i.val ≤ k) = Ico i.val n := by
      ext
      simp [and_comm]
    rw [eq,sum_Ico_eq_sub _ i.isLt.le,sum_range_sub',sum_range_sub']
    simp [f,i.isLt]

private theorem expand {α : Type} [Fintype α] (a : α → ℝ) (g : α → Fin n)
    (s w : Fin n → ℝ) (e : ∀ i, s i = ∑ u, if i ≤ u then w u else 0) :
    ∑ i, a i * s (g i) = ∑ u, (∑ i, if g i ≤ u then a i else 0) * w u := by
  simp_rw [e,mul_sum]
  rw [sum_comm]
  simp [sum_mul,mul_ite,ite_mul]

/-- Prefix dominance implies dominance against each nonnegative decreasing profile. -/
theorem liftPrefix {α β : Type} [Fintype α] [Fintype β]
    (a : α → ℝ) (b : β → ℝ) (f : α → Fin n) (g : β → Fin n)
    {s : Fin n → ℝ} (p : ∀ i, 0 ≤ s i) (m : Antitone s)
    (l : ∀ u, (∑ i, if f i ≤ u then a i else 0) ≤ ∑ j, if g j ≤ u then b j else 0) :
    ∑ i, a i * s (f i) ≤ ∑ j, b j * s (g j) := by
  obtain ⟨w,hw,e⟩ := layer p m
  rw [expand _ _ _ _ e,expand b _ _ _ e]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (l i) (hw i)

/-- Partial fractional transport with unit row and column capacities.
Reversing two tails of length n − h minimizes every nonnegative
decreasing separable price. This includes tied and zero values. -/
theorem partialOpposite {s t : Fin n → ℝ}
    (p : ∀ i, 0 ≤ s i) (m : Antitone s) (r : ∀ j, 0 ≤ t j) (a : Antitone t)
    (W : Fin n → Fin n → ℝ) (pos : ∀ i j, 0 ≤ W i j)
    (row : ∀ i, ∑ j, W i j ≤ 1) (col : ∀ j, ∑ i, W i j ≤ 1)
    (mass : (n:ℝ) - h ≤ ∑ i, ∑ j, W i j) :
    (∑ i : Fin n, if h ≤ i.val then s i * t (flipAt h i) else 0) ≤
      ∑ i, ∑ j, W i j * (s i * t j) := by
  have step (v : Fin n) :
      (∑ i : Fin n, if h ≤ i.val ∧ flipAt h i ≤ v then s i else 0) ≤
      ∑ z : Fin n × Fin n, if z.2 ≤ v then W z.1 z.2 * s z.1 else 0 := by
    have cut (u : Fin n) := corner pos row col mass u v
    have k := liftPrefix (fun i => if h ≤ i.val ∧ flipAt h i ≤ v then 1 else 0)
      (fun z : Fin n × Fin n => if z.2 ≤ v then W z.1 z.2 else 0) id Prod.fst p m
      (fun u => by
        simpa only [id_eq,Fintype.sum_prod_type,← ite_and,and_comm,and_left_comm,and_assoc] using cut u)
    simpa [ite_mul] using k
  have z := liftPrefix (fun i : Fin n => if h ≤ i.val then s i else 0)
    (fun z : Fin n × Fin n => W z.1 z.2 * s z.1) (flipAt h) Prod.snd r a
    (fun v => by simpa [← ite_and,and_comm] using step v)
  simpa [ite_mul,mul_assoc,Fintype.sum_prod_type] using z

/-- Equal profiles on both ports. Every partial plan of the prescribed
mass costs at least the sum of the opposite products. -/
theorem partialLower (_q : h ≤ n) {s : Fin n → ℝ} (p : ∀ i, 0 ≤ s i) (m : Antitone s)
    (W : Fin n → Fin n → ℝ) (pos : ∀ i j, 0 ≤ W i j)
    (row : ∀ i, ∑ j, W i j ≤ 1) (col : ∀ j, ∑ i, W i j ≤ 1)
    (mass : (n:ℝ) - h ≤ ∑ i, ∑ j, W i j) :
    pairSum h s ≤ ∑ i, ∑ j, W i j * (s i * s j) :=
  partialOpposite p m p m W pos row col mass

end Incidence.Pure
