module

public import CRT.Algebraic.Observation.MonitorEnergy
public import CRT.Algebraic.Observation.KernelPlane

/-!
# The marked monitor on a single shared bank

At a saturated identity block every affordable kernel is a symmetric
graph. Skewness balances its two aggregate response energies, which
forces the worst direction to cost at least the average of the two
spectral prices. Compare `fixedPrice` with `turnedPrice`.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Monitor
open Matrix ProjectiveProductPrograms
variable {n k : ℕ} {J A B D : Sq n} {a b r : ℝ}

/-- The full physical kernel has to satisfy the monitoring cap.
The product budget constrains the polar form of the actual output. -/
def Attained (J B : Sq n) (k : ℕ) (a b r : ℝ) :=
  ∃ (p : TupleProgram (n+n) k Unit) (A D : Sq n), polar n p = block A B D ∧
    ∀ x y, block A B D *ᵥ Sum.elim x y = 0 →
      loss J a b x y ≤ r * (energy x + energy y)

/-- Real quarter turns are orthogonal for the transpose as well. -/
theorem orthogonal (t : Rotation J) : J.transpose * J = 1 := by
  apply ext_of_mulVec_single
  intro i
  rw [t.skew,← mulVec_mulVec,neg_mulVec,t.twice,neg_neg,one_mulVec]

/-- Unit pure blocks always attain the rank budget for a transpose-orthogonal wiring. -/
theorem fitOrthogonal (e : B.transpose * B = 1) (q : n = 2*k) :
    Fits 1 B 1 k := by
  refine ⟨by simp [Matrix.IsSymm],by simp [Matrix.IsSymm],?_⟩
  have h := Kernel.frameCriterion (k := k) (1 : Sq n) B 1
  rw [show Kernel.width n n k = n by unfold Kernel.width; omega] at h
  apply h.mpr
  refine ⟨1,-B.transpose,?_,?_,by simp⟩
  · intro u v ev
    have a : (1 : Sq n) *ᵥ u = (1 : Sq n) *ᵥ v := funext fun i => congrFun ev (.inl i)
    simpa using a
  · simp [mul_eq_one_comm.mp e]

/-- Every eligible saturated bank supplies a feasible frame for the
plane problem. This step requires no special wiring. -/
theorem relax (q : n = 2*k) (h : Attained J B k a b r) : Relaxed J a b r := by
  obtain ⟨p,A,D,hp,cap⟩ := h
  have g := Kernel.frameCriterion (k := k) A B D
  rw [show Kernel.width n n k = n by unfold Kernel.width; omega] at g
  obtain ⟨X,Y,i,u,v⟩ := g.mp (ofProgram hp).2.2
  have e (x : Fin n → ℂ) : Kernel.stack X Y *ᵥ x = Sum.elim (X *ᵥ x) (Y *ᵥ x) := by
    funext j
    cases j <;> rfl
  refine ⟨X.mulVecLin,Y.mulVecLin,?_,fun x => cap _ _ ?_⟩
  · intro x y m
    apply i
    rw [e,e,show X *ᵥ x = X *ᵥ y from congrArg Prod.fst m,
      show Y *ᵥ x = Y *ᵥ y from congrArg Prod.snd m]
  · change block A B D *ᵥ Sum.elim (X *ᵥ x) (Y *ᵥ x) = 0
    rw [← e,mulVec_mulVec,block,(Kernel.split A B D X Y).mpr ⟨u,v⟩,zero_mulVec]

/-- Reversing the skew term leaves the total squared response unchanged
for every symmetric graph, without any unitary assumption on the graph. -/
theorem balanced (t : Rotation J) (s : A.IsSymm) :
    ∑ i, energy (-A.col i - J.col i) = ∑ i, energy (-A.col i + J.col i) := by
  unfold energy
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have skew : J i j = -J j i := congrArg (fun M : Sq n => M j i) t.skew
  change ‖-A i j - J i j‖^2 = ‖-A j i + J j i‖^2
  rw [s.apply j i,skew,sub_neg_eq_add]

/-- Total squared energy of the two monitor readings before weighting. -/
theorem pairEnergy (t : Rotation J) (x y : Fin n → ℂ) :
    energy (y-J *ᵥ x) + energy (y+J *ᵥ x) = 2*(energy x+energy y) := by
  have e := split t 1 1 x y
  simpa [loss] using e

private theorem balanceLower (t : Rotation J) (hn : 0 < n) (s : A.IsSymm)
    (cap : ∀ x, loss J a b x (-(A *ᵥ x)) ≤ r * (energy x + energy (-(A *ᵥ x)))) :
    a + b ≤ r := by
  let f (i : Fin n) : Fin n → ℂ := Pi.single i 1
  let total := ∑ i, (energy (f i) + energy (-A.col i))
  have pos : 0 < total := by
    apply Finset.sum_pos
    · intro i _
      have unit : energy (f i) = 1 := by
        unfold energy
        rw [Finset.sum_eq_single i]
        · simp [f]
        · intro j _ hji
          simp [f,hji]
        · simp
      rw [unit]
      unfold energy
      positivity
    exact ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => pairEnergy t (f i) (-A.col i))
  simp only [f,mulVec_single_one,Finset.sum_add_distrib,← Finset.mul_sum] at eq
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => cap (f i)
  simp only [loss,f,mulVec_single_one,Finset.sum_add_distrib,← Finset.mul_sum] at h
  have g := balanced t s
  apply (mul_le_mul_iff_left₀ pos).mp
  unfold total
  rw [Finset.sum_add_distrib]
  unfold f
  linear_combination h - (a+b)/2 * eq - (a-b)/2 * g

private theorem fixedKernel (q : n = 2*k) (h : Fits A 1 D k) (x : Fin n → ℂ) :
    block A 1 D *ᵥ Sum.elim x (-(A *ᵥ x)) = 0 := by
  have eq := forced h q.ge (by simp)
  simp only [transpose_one,inv_one,mul_one] at eq
  rw [block,fromBlocks_mulVec]
  have a : (1 : Sq n).transpose *ᵥ x + D *ᵥ (-(A *ᵥ x)) = 0 := by
    rw [transpose_one,one_mulVec,mulVec_neg,mulVec_mulVec,eq,one_mulVec,add_neg_cancel]
  funext i
  cases i with
  | inl i => exact congrFun (show A *ᵥ x + (1 : Sq n) *ᵥ (-(A *ᵥ x)) = 0 by simp) i
  | inr i => exact congrFun a i

/-- On the negative identity graph the two output energies agree in every direction. -/
theorem flat (t : Rotation J) (x : Fin n → ℂ) :
    energy (-x-J *ᵥ x) = energy (-x+J *ᵥ x) := by
  rw [← t.iso (-x+J *ᵥ x),mulVec_add,mulVec_neg,t.twice,add_comm,sub_eq_add_neg]

/-- At fixed identity wiring the best possible worst-direction price
is the arithmetic mean of the two spectral prices. No pure cap is
imposed in the lower bound. Identity pure blocks attain both unit caps. -/
theorem fixedPrice (t : Rotation J) (hn : 0 < n) (q : n = 2*k) (a b : ℝ) :
    IsLeast {r | Attained J 1 k a b r} (a+b) := by
  constructor
  · obtain ⟨p,h,_⟩ := (bank 1 1 1).mp (fitOrthogonal (by simp) q)
    refine ⟨p,1,1,h,fun x y e => ?_⟩
    rw [block,fromBlocks_mulVec] at e
    have m : x + y = 0 := by
      have z : (1 : Sq n) *ᵥ x + (1 : Sq n) *ᵥ y = 0 := funext fun i => congrFun e (.inl i)
      simpa using z
    rw [eq_neg_of_add_eq_zero_right m]
    have d := pairEnergy t x (-x)
    have l := flat t x
    unfold loss
    linear_combination (a+b)/2 * d + (a-b)/2 * l
  rintro r ⟨p,A,D,h,cap⟩
  have f := ofProgram h
  exact balanceLower t hn f.1 fun x => cap _ _ (fixedKernel q f x)

/-- Turning the mixed block with a signed permutation realizes the low
plane, at the same product count and with the same monitor. -/
theorem turnedPrice (t : Rotation J) (hn : 0 < n) (q : n = 2*k) (w : b ≤ a) :
    IsLeast {r | Attained J J k a b r} (2*b) := by
  refine ⟨?_,fun _ c => (planePrice t hn w).2 (relax q c)⟩
  obtain ⟨p,h,_⟩ := (bank 1 J 1).mp (fitOrthogonal (orthogonal t) q)
  refine ⟨p,1,1,h,fun x y e => ?_⟩
  rw [block,fromBlocks_mulVec] at e
  have z : J.transpose *ᵥ x + (1 : Sq n) *ᵥ y = 0 := funext fun i => congrFun e (.inr i)
  rw [t.skew,neg_mulVec,one_mulVec,neg_add_eq_zero] at z
  simp [split t,z,energy]

end Incidence.Pure.Monitor
