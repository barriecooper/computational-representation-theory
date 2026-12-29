module

public import CRT.Algebraic.Observation.PlaneMargin
public import CRT.Algebraic.Observation.MonitorAdapter

/-!
# Sharp tolerance on a selected plane

Keep identity pins and pay a full port of slots. The rotated graph
witnesses `sharpPlane`. There is no assertion of universal safety.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Monitor
open Matrix Module
variable {n l k : ℕ} {A D J : Sq n} {a b τ r ε : ℝ}
open ProjectiveProductPrograms
variable {c s : ℝ}

/-- Transfer a response inequality proved in squared coordinates. -/
theorem ofSquare {M : Table n} {x y : Fin n → ℂ} (h : 0 ≤ τ)
    (e : response M x y ^ 2 ≤ τ^2 * (energy x + energy y)) :
    response M x y ≤ τ * size x y := by
  rw [← size_sq,← mul_pow] at e
  exact le_of_sq_le_sq e (mul_nonneg h (amp_nn _))

private theorem scaled (s : ℝ) (x : Fin n → ℂ) :
    energy ((s:ℂ) • x) = s^2 * energy x := by
  simp [energy,Finset.mul_sum,mul_pow]

private theorem back (t : Rotation J) (h : c^2+s^2 = 1) (x : Fin n → ℂ) :
    adapter J c s *ᵥ adapter J (-c) s *ᵥ x = -x := by
  have e : (c:ℂ)^2+(s:ℂ)^2 = 1 := by exact_mod_cast h
  simp only [adapter,add_mulVec,smul_mulVec,one_mulVec,mulVec_add,mulVec_smul,t.twice]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,Complex.ofReal_neg]
  linear_combination -x i * e

private theorem exactRows (t : Rotation J) (h : c^2+s^2 = 1) (x : Fin n → ℂ)
    (y : Fin n → ℂ) (e : y = adapter J (-c) s *ᵥ x) :
    response (block ((c:ℂ) • 1) 1 ((c:ℂ) • 1)) x y ^ 2 =
      s^2 * (energy x + energy y) := by
  have left : (c:ℂ) • x + y = (s:ℂ) • (J *ᵥ x) := by
    rw [e,adapter,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,Complex.ofReal_neg,neg_smul]
    abel
  have right : x + (c:ℂ) • y = ((-s:ℝ):ℂ) • (J *ᵥ y) := by
    have d : adapter J c s *ᵥ y = -x := by rw [e,back t h]
    rw [adapter,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec] at d
    rw [Complex.ofReal_neg,neg_smul,eq_neg_iff_add_eq_zero,add_assoc,d,add_neg_cancel]
  rw [response,block,fromBlocks_mulVec,transpose_one,smul_mulVec,smul_mulVec,
    one_mulVec,one_mulVec]
  change size ((c:ℂ) • x + y) (x + (c:ℂ) • y) ^ 2 = _
  rw [left,right]
  rw [size_sq,scaled,scaled,t.iso,t.iso,neg_sq,mul_add]

/-- For each point of the unit quadrant there is a bank with identity
mixed block and a full selected plane reaching the obstruction exactly. -/
theorem sharpPlane (t : Rotation J) (h : c^2+s^2 = 1) (hs : 0 ≤ s) (a b : ℝ) :
    ∃ p : TupleProgram (n+n) n Unit,
      polar n p = block ((c:ℂ) • 1) 1 ((c:ℂ) • 1) ∧
      Plane (polar n p) J n a b s (a+b-(a-b)*s) := by
  let C : Sq n := (c:ℂ) • 1
  have f : Fits C 1 C n := by
    have d : C.IsSymm := by simp [IsSymm,C]
    refine ⟨d,d,?_⟩
    simpa [two_mul] using (block C 1 C).rank_le_card_width
  obtain ⟨p,u,_⟩ := (bank C 1 C).mp f
  refine ⟨p,u,?_⟩
  rw [u]
  refine ⟨LinearMap.id,(adapter J (-c) s).mulVecLin,fun _ _ g => congrArg Prod.fst g,
    fun x => ofSquare hs (exactRows t h x _ rfl).le,fun x => ?_⟩
  change loss J a b x (adapter J (-c) s *ᵥ x) ≤ _
  rw [adapterLoss t h x _ _ (back t h x),flat t,sub_self,neg_add_cancel]
  simp only [LinearMap.id_apply,Matrix.mulVecLin_apply,adapterIso t (show (-c)^2+s^2 = 1 by rwa [neg_sq])]
  simp [energy]

end Incidence.Pure.Monitor
