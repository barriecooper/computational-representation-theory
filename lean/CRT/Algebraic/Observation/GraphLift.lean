module

public import CRT.Algebraic.Observation.KernelExtension

/-!
# Which proposed graph couplings lift?

For two injected projections the only compatibility check left is
transpose symmetry of the cross-pairing on the proposed plane.
This test concerns inclusion in the kernel, with no pure tariff.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Kernel
open Matrix ProjectiveProductPrograms
variable {m n k : ℕ}

/-- A graph of the required dimension is contained in the kernel
of an affordable program exactly when its mixed pairing is symmetric. -/
theorem graphLift (B : Rect m n) (X : Rect m (width m n k)) (Y : Rect n (width m n k))
    (x : Function.Injective X.mulVec) (y : Function.Injective Y.mulVec) :
    (∃ (p : TupleProgram (m+n) k Unit) (A : Sq m) (D : Sq n),
      table m n p = fromBlocks A B B.transpose D ∧ table m n p * stack X Y = 0) ↔
      (X.transpose * (B * Y)).IsSymm := by
  constructor
  · rintro ⟨p,A,D,e,t⟩
    rw [e,split] at t
    have a := ((rectangular A B D).mp ⟨p,e⟩).1
    have g := ((symmetricExtension X (-(B * Y))).mp ⟨A,a,t.1⟩).2
    simpa only [Matrix.mul_neg,Matrix.IsSymm,transpose_neg,neg_inj] using g
  intro h
  have g : (Y.transpose * (B.transpose * X)).IsSymm := by
    rw [show Y.transpose * (B.transpose * X) = X.transpose * (B * Y) by
      simpa only [transpose_mul,transpose_transpose,Matrix.mul_assoc] using h.eq]
    exact h
  obtain ⟨A,a,u⟩ := (symmetricExtension X (-(B * Y))).mpr
    ⟨by rw [LinearMap.ker_eq_bot.mpr (show Function.Injective X.mulVecLin from x)]; exact bot_le,
      by rw [Matrix.mul_neg]; exact h.neg⟩
  obtain ⟨D,d,v⟩ := (symmetricExtension Y (-(B.transpose * X))).mpr
    ⟨by rw [LinearMap.ker_eq_bot.mpr (show Function.Injective Y.mulVecLin from y)]; exact bot_le,
      by rw [Matrix.mul_neg]; exact g.neg⟩
  have j : Function.Injective (stack X Y).mulVec :=
    fun _ _ e => x (funext fun i => congrFun e (.inl i))
  obtain ⟨p,e⟩ := (rectangular (k := k) A B D).mpr
    ⟨a,d,(frameCriterion A B D).mpr ⟨X,Y,j,u,v⟩⟩
  exact ⟨p,A,D,e,by rw [e,split]; exact ⟨u,v⟩⟩

end Incidence.Pure.Kernel
