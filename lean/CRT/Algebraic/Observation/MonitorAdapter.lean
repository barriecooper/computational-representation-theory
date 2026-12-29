module

public import CRT.Algebraic.Observation.MonitorBank

/-!
# How far must a wire adapter turn?

Let the mixed table vary along the rotations cI+sJ, while keeping
the two physical monitors fixed. For nonnegative s the exact price
`adapterPrice` interpolates linearly between the two endpoint prices.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Monitor
open Matrix
variable {n k : ℕ} {A D J : Sq n} {a b r c s : ℝ}

/-- Fixed real rotation of the second port in each marked wire pair. -/
def adapter (J : Sq n) (c s : ℝ) : Sq n := (c : ℂ) • 1 + (s : ℂ) • J

private theorem turn (t : Rotation J) (x : Fin n → ℂ) :
    adapter J c s *ᵥ J *ᵥ x = (c : ℂ) • (J *ᵥ x) - (s : ℂ) • x := by
  rw [adapter,add_mulVec,smul_mulVec,smul_mulVec,t.twice,one_mulVec,smul_neg,sub_eq_add_neg]

private theorem rigid (t : Rotation J) (u : c^2+s^2 = 1) :
    (adapter J c s).transpose * adapter J c s = 1 := by
  have h : (c:ℂ)^2+(s:ℂ)^2 = 1 := by exact_mod_cast u
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec]
  simp only [adapter,transpose_add,transpose_smul,transpose_one,t.skew,add_mulVec,
    smul_mulVec,neg_mulVec,one_mulVec,mulVec_add,mulVec_smul,t.twice]
  funext j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply]
  linear_combination ((Pi.single i 1 : Fin n → ℂ) j)*h

/-- A real unit-circle adapter preserves the physical Euclidean metric. -/
theorem adapterIso (t : Rotation J) (u : c^2+s^2 = 1) (x : Fin n → ℂ) :
    energy (adapter J c s *ᵥ x) = energy x := by
  have eq : energy (adapter J c s *ᵥ x) = c^2 * energy x + s^2 * energy (J *ᵥ x) +
      c*s/2 * (energy (-x-J *ᵥ x) - energy (-x+J *ᵥ x)) := by
    rw [adapter,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec]
    simp only [energy,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,Pi.sub_apply,
      Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [eq,flat t,t.iso,sub_self,mul_zero,add_zero,← add_mul,u,one_mul]

private theorem contrast (z v x : Fin n → ℂ) (c s : ℝ) :
    energy (z - ((c:ℂ) • v - (s:ℂ) • x)) - energy (z + ((c:ℂ) • v - (s:ℂ) • x)) =
    c * (energy (z-v) - energy (z+v)) - s * (energy (z-x) - energy (z+x)) := by
  simp only [energy,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
    Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- Decomposition into the optimum, a skew contrast which sums to zero
on symmetric graphs, and a nonnegative cost for departing from the lift. -/
theorem adapterLoss (t : Rotation J) (u : c^2+s^2 = 1)
    (x y z : Fin n → ℂ) (e : adapter J c s *ᵥ y = z) :
    loss J a b x y =
      (a+b-(a-b)*s)*(energy x+energy z) +
      (a-b)*c/2*(energy (z-J *ᵥ x) - energy (z+J *ᵥ x)) + (a-b)*s*energy (z+x) := by
  have f : energy (y-J *ᵥ x) - energy (y+J *ᵥ x) =
      c * (energy (z-J *ᵥ x) - energy (z+J *ᵥ x)) -
      s * (energy (z-x) - energy (z+x)) := by
    rw [← adapterIso t u (y-J *ᵥ x),← adapterIso t u (y+J *ᵥ x),mulVec_sub,mulVec_add,
      turn t,e,contrast]
  have h := pairEnergy t x y
  rw [← adapterIso t u y,e] at h
  have p : energy (z+x) + energy (z-x) = 2 * (energy z + energy x) := by
    unfold energy
    simp only [Pi.add_apply,Pi.sub_apply,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => parallelogram_law_with_norm ℂ (z i) (x i)
  unfold loss
  linear_combination (a+b)/2*h + (a-b)/2*f - s*(a-b)/2*p

private theorem adapterLower (t : Rotation J) (u : c^2+s^2 = 1)
    (w : b ≤ a) (hs : 0 ≤ s) (hn : 0 < n) (q : n = 2*k)
    (h : Attained J (adapter J c s) k a b r) : a+b-(a-b)*s ≤ r := by
  obtain ⟨p,A,D,hp,cap⟩ := h
  let B := adapter J c s
  have v := Matrix.isUnit_det_of_left_inverse (rigid t u)
  have fit := ofProgram hp
  have o : D * B⁻¹ * A = B.transpose := forced fit q.ge v.ne_zero
  have bound (x : Fin n → ℂ) :
      (a+b-(a-b)*s)*(energy x+energy (-(A *ᵥ x))) +
      (a-b)*c/2*(energy (-(A *ᵥ x)-J *ᵥ x) - energy (-(A *ᵥ x)+J *ᵥ x)) ≤
      r*(energy x+energy (-(A *ᵥ x))) := by
    let y := -(B⁻¹ *ᵥ A *ᵥ x)
    have eq : B *ᵥ y = -(A *ᵥ x) := by
      unfold y
      rw [mulVec_neg,mulVec_mulVec,mul_nonsing_inv _ v,one_mulVec]
    have low : B.transpose *ᵥ x + D *ᵥ y = 0 := by
      unfold y
      rw [mulVec_neg,mulVec_mulVec,mulVec_mulVec,o,add_neg_cancel]
    have e : block A B D *ᵥ Sum.elim x y = 0 := by
      rw [block,fromBlocks_mulVec]
      funext i
      cases i with
      | inl i => exact congrFun (show A *ᵥ x + B *ᵥ y = 0 by rw [eq,add_neg_cancel]) i
      | inr i => exact congrFun low i
    have p := cap x y e
    rw [adapterLoss t u x y _ eq,← adapterIso t u y,show adapter J c s *ᵥ y = _ from eq] at p
    exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr w) hs) (by unfold energy; positivity))) p
  let f (i : Fin n) : Fin n → ℂ := Pi.single i 1
  let total := ∑ i, (energy (f i) + energy (-A.col i))
  have pos : 0 < total := by
    apply Finset.sum_pos
    · intro i _
      apply add_pos_of_pos_of_nonneg _ (by unfold energy; positivity)
      exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,by simp [f]⟩
    exact ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have boundSum := Finset.sum_le_sum (s := Finset.univ) fun i _ => bound (f i)
  simp only [f,mulVec_single_one,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_sub_distrib,balanced t fit.1,sub_self,mul_zero,add_zero] at boundSum
  apply (mul_le_mul_iff_left₀ pos).mp
  unfold total
  rw [Finset.sum_add_distrib]
  exact boundSum

/-- Sharp worst-direction threshold under the same product count for
each specified adapter, including both endpoint designs. -/
theorem adapterPrice (t : Rotation J) (u : c^2+s^2 = 1)
    (w : b ≤ a) (hs : 0 ≤ s) (hn : 0 < n) (q : n = 2*k) :
    IsLeast {r | Attained J (adapter J c s) k a b r} (a+b-(a-b)*s) := by
  refine ⟨?_,fun _ => adapterLower t u w hs hn q⟩
  obtain ⟨p,h,_⟩ := (bank 1 (adapter J c s) 1).mp (fitOrthogonal (rigid t u) q)
  refine ⟨p,1,1,h,fun x y e => ?_⟩
  rw [block,fromBlocks_mulVec] at e
  have z : (1 : Sq n) *ᵥ x + adapter J c s *ᵥ y = 0 := funext fun i => congrFun e (.inl i)
  rw [one_mulVec] at z
  have eq := eq_neg_of_add_eq_zero_right z
  rw [adapterLoss t u x y _ eq,← adapterIso t u y,eq,flat t,sub_self,neg_add_cancel]
  simp [energy]

end Incidence.Pure.Monitor
