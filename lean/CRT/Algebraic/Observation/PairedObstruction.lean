module

public import CRT.Algebraic.Observation.PureCaps

/-!
# Two simultaneous cuts of the active spectrum

Formalization of the dimension argument supplied by Dot in Issue 450.
The same kernel element has to satisfy both support restrictions.
Use squared Euclidean energy so no square-root convention is needed.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure
open Module Matrix
variable {n k : ℕ} {A B D : Sq n}

/-- Squared Euclidean norm on the original complex coordinates. -/
def energy (x : Fin n → ℂ) := ∑ i, ‖x i‖^2

/-- Euclidean operator cap, with nonnegativity included. -/
def Op (A : Sq n) (b : ℝ) :=
  0 ≤ b ∧ ∀ x, energy (A *ᵥ x) ≤ b^2 * energy x

/-- Positive singular directions after compression. -/
def spectrum (s : Fin n → ℝ) : Sq n := diagonal fun i => (s i : ℂ)

private theorem energy_pos {x : Fin n → ℂ} (a : x ≠ 0) : 0 < energy x := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp a
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,pow_pos (norm_pos_iff.mpr h) _⟩

private def tailIndex (a : Fin n) (i : Fin (n-1-a.val)) : Fin n :=
  ⟨a.val+1+i.val,by omega⟩

private theorem both (h : Fits A B D k) (i j : Fin n) (e : 2*k ≤ i.val+j.val+1) :
    ∃ w : Fin n ⊕ Fin n → ℂ, w ≠ 0 ∧ block A B D *ᵥ w = 0 ∧
      (∀ l : Fin n, i < l → w (.inl l) = 0) ∧ (∀ l : Fin n, j < l → w (.inr l) = 0) := by
  let K := LinearMap.ker (block A B D).mulVecLin
  let b : Fin (n-1-i.val) ⊕ Fin (n-1-j.val) → Fin n ⊕ Fin n :=
    Sum.map (tailIndex i) (tailIndex j)
  let F := (LinearMap.funLeft ℂ ℂ b).domRestrict K
  have q : ¬ Function.Injective F := by
    intro z
    have d := LinearMap.finrank_le_finrank_of_injective z
    have m := (block A B D).mulVecLin.finrank_range_add_finrank_ker
    change (block A B D).rank + finrank ℂ K = _ at m
    simp only [Module.finrank_pi,Fintype.card_sum,Fintype.card_fin] at m d
    have := h.2.2
    omega
  obtain ⟨w,hw,u⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt LinearMap.ker_eq_bot.mp q)
  have t (a) : w.val (b a) = 0 := congrFun (LinearMap.mem_ker.mp hw) a
  refine ⟨w.val,fun g => u (Subtype.ext g),w.property,?_,?_⟩
  · intro l hl
    let a : Fin (n-1-i.val) := ⟨l.val-i.val-1,by omega⟩
    have m : tailIndex i a = l := Fin.ext (by simp only [tailIndex,a]; omega)
    rw [← m]
    exact t (.inl a)
  intro l hl
  let a : Fin (n-1-j.val) := ⟨l.val-j.val-1,by omega⟩
  have m : tailIndex j a = l := Fin.ext (by simp only [tailIndex,a]; omega)
  rw [← m]
  exact t (.inr a)

private theorem cut {s : Fin n → ℝ} (p : ∀ i, 0 < s i) (m : Antitone s)
    {x y : Fin n → ℂ} (i : Fin n) (l : ∀ j, i < j → x j = 0)
    {b : ℝ} (a : Op A b) (e : A *ᵥ y + spectrum s *ᵥ x = 0) :
    s i ^ 2 * energy x ≤ b ^ 2 * energy y := by
  have u : spectrum s *ᵥ x = -(A *ᵥ y) := eq_neg_of_add_eq_zero_right e
  suffices s i ^ 2 * energy x ≤ energy (spectrum s *ᵥ x) by
    rw [u,show energy (-(A *ᵥ y)) = energy (A *ᵥ y) by simp [energy]] at this
    exact this.trans (a.2 y)
  rw [energy,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [spectrum,mulVec_diagonal,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (p j)]
  rcases le_or_gt j i with g|g
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (p i).le (m g) 2) (sq_nonneg _)
  simp [l j g]

/-- Every pair of prefix lengths with total greater than twice the
budget gives a necessary product bound. -/
theorem pairedLower {s : Fin n → ℝ} (p : ∀ i, 0 < s i) (m : Antitone s)
    {δ P : ℝ} (a : Op A δ) (d : Op D P) (h : Fits A (spectrum s) D k)
    (i j : Fin n) (e : 2*k ≤ i.val+j.val+1) : s i*s j ≤ δ*P := by
  obtain ⟨w,nz,r,l,u⟩ := both h i j e
  let x := w ∘ Sum.inl
  let y := w ∘ Sum.inr
  rw [block,fromBlocks_mulVec] at r
  have f : A *ᵥ x + spectrum s *ᵥ y = 0 := funext fun v => congrFun r (.inl v)
  have g : D *ᵥ y + spectrum s *ᵥ x = 0 := by
    rw [add_comm,← show (spectrum s).transpose = spectrum s by simp [spectrum]]
    exact funext fun v => congrFun r (.inr v)
  have left := cut p m i (x := x) l d g
  have right := cut p m j (x := y) u a f
  have hx : x ≠ 0 := by
    intro z
    have zy : y = 0 := by
      by_contra b
      rw [z,show energy (0 : Fin n → ℂ) = 0 by simp [energy],mul_zero] at right
      exact (mul_pos (sq_pos_of_pos (p j)) (energy_pos b)).not_ge right
    exact nz (funext fun v => Sum.rec (fun t => congrFun z t) (fun t => congrFun zy t) v)
  have t := (mul_le_mul_of_nonneg_left right (sq_nonneg P))
  have b : (s i * s j)^2 * energy x ≤ (δ*P)^2 * energy x := by
    linear_combination (s j)^2 * left + t
  exact le_of_sq_le_sq ((mul_le_mul_iff_left₀ (energy_pos hx)).mp b) (mul_nonneg a.1 d.1)

end Incidence.Pure
