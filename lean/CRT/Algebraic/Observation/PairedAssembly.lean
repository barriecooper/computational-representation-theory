module

public import CRT.Algebraic.Observation.PairedObstruction

/-!
# Opposite pairing on the active diagonal

Dot's construction reverses a tail of the singular list. The private
row of each paired direction becomes a multiple of one hub row.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure
open Module Matrix Submodule
variable {n k h : ℕ}

/-- Leave the first h positions fixed and reverse the remaining positions. -/
def flipAt (h : ℕ) (i : Fin n) : Fin n :=
  if _a : i.val < h then i else ⟨n+h-1-i.val,by omega⟩

/-- The tail reversal is its own inverse. -/
theorem flips (h : ℕ) : Function.Involutive (flipAt (n := n) h) := by
  intro i
  apply Fin.ext
  unfold flipAt
  split_ifs <;> simp_all <;> omega

/-- A tail index and its reflection have fixed sum, and both lie in the tail. -/
theorem tail {i : Fin n} (a : h ≤ i.val) :
    h ≤ (flipAt h i).val ∧ i.val + (flipAt h i).val + 1 = n+h := by
  unfold flipAt
  split
  · omega
  · change h ≤ n+h-1-i.val ∧ i.val + (n+h-1-i.val) + 1 = n+h
    omega

/-- Put weights on the reversed tail and leave every other entry zero. -/
def stripe (h : ℕ) (w : Fin n → ℂ) : Sq n :=
  Matrix.of fun i j => if i.val < h then 0 else if flipAt h i = j then w i else 0

/-- Weights constant on reflection orbits give a symmetric stripe. -/
theorem stripeSym (w : Fin n → ℂ) (a : ∀ i, w (flipAt h i) = w i) :
    (stripe h w).IsSymm := by
  apply Matrix.ext
  intro i j
  have eq : flipAt h j = i ↔ flipAt h i = j :=
    ⟨fun e => by rw [← e,flips h j],fun e => by rw [← e,flips h i]⟩
  by_cases e : flipAt h i = j
  · subst j
    by_cases b : i.val < h
    · rw [show flipAt h i = i by simp [flipAt,b]]
      rfl
    simp [stripe,flips h i,b,not_lt.mpr (tail (not_lt.mp b)).1,a]
  simp [stripe,eq,e]

private theorem stripeOp {b : ℝ} (p : 0 ≤ b) (w : Fin n → ℂ)
    (a : ∀ i, h ≤ i.val → ‖w i‖ ≤ b) : Op (stripe h w) b := by
  refine ⟨p,fun x => ?_⟩
  let e : Fin n ≃ Fin n := ⟨flipAt h,flipAt h,flips h,flips h⟩
  unfold energy
  rw [Finset.mul_sum,← Equiv.sum_comp e (fun i => b^2 * ‖x i‖^2)]
  apply Finset.sum_le_sum
  intro i _
  by_cases z : i.val < h
  · simp [stripe,mulVec,dotProduct,z]
    positivity
  simp only [mulVec,dotProduct,stripe,Matrix.of_apply,ite_eq_right z,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (a i (not_lt.mp z)) 2)
    (sq_nonneg _)

/-- A row certificate for the product budget. The paired lower rows are redundant. -/
theorem rowLimit (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (q : h ≤ n)
    (r : ∀ i : Fin n, h ≤ i.val → ∃ a : ℂ, M.row (.inr i) = a • M.row (.inl (flipAt h i))) :
    M.rank ≤ n + h := by
  let b : Fin n ⊕ Fin h → Fin n ⊕ Fin n := Sum.map id (Fin.castLE q)
  have a : M.rank ≤ (M.submatrix b id).rank := by
    rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
    apply Submodule.finrank_mono
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases i with i|i
    · exact subset_span ⟨.inl i,rfl⟩
    by_cases l : i.val < h
    · exact subset_span ⟨.inr ⟨i.val,l⟩,rfl⟩
    obtain ⟨c,e⟩ := r i (not_lt.mp l)
    rw [e]
    exact Submodule.smul_mem _ _ (subset_span ⟨.inl (flipAt h i),rfl⟩)
  simpa using a.trans (M.submatrix b id).rank_le_card_height

/-- Sharp threshold on every positive active diagonal in the
intermediate regime. The paired indices are zero-based. -/
theorem pairedPrice {s : Fin n → ℝ} (p : ∀ i, 0 < s i) (m : Antitone s)
    {δ P : ℝ} (a : 0 < δ) (b : 0 ≤ P) (q : h ≤ n) (eq : n+h = 2*k) :
    (∃ A D, Fits A (spectrum s) D k ∧ Op A δ ∧ Op D P) ↔
      ∀ i j : Fin n, i.val+j.val+1 = 2*k → s i * s j ≤ δ*P := by
  constructor
  · rintro ⟨A,D,f,c,d⟩ i j e
    exact pairedLower p m c d f i j e.ge
  intro g
  let w := fun i : Fin n => ((s i : ℂ) * s (flipAt h i)) / δ
  let A := stripe (n := n) h (fun _ => δ)
  let D := stripe h w
  have u : (δ : ℂ) ≠ 0 := by exact_mod_cast a.ne'
  have c : Op A δ := stripeOp a.le _ fun _ _ => by simp [abs_of_pos a]
  have d : Op D P := by
    apply stripeOp b
    intro i l
    have t := g i (flipAt h i) ((tail l).2.trans eq)
    simp only [w,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (p _),
      abs_of_pos a]
    exact (div_le_iff₀ a).mpr (by rwa [mul_comm P])
  refine ⟨A,D,⟨stripeSym _ (fun _ => rfl),stripeSym _ ?_,?_⟩,c,d⟩
  · intro i
    simp only [w,flips h i,mul_comm]
  rw [← eq]
  apply rowLimit _ q
  intro i l
  refine ⟨(s i : ℂ)/δ,?_⟩
  funext j
  rcases j with j|j
  · by_cases z : i = j
    · subst j
      simp [Matrix.row,block,A,stripe,not_lt.mpr (tail l).1,spectrum,flips h i,u]
    simp [Matrix.row,block,A,stripe,spectrum,flips h i,z]
  by_cases z : flipAt h i = j
  · subst j
    simp [Matrix.row,block,D,stripe,not_lt.mpr l,spectrum,w]
    ring
  simp [Matrix.row,block,D,stripe,spectrum,z]

end Incidence.Pure
