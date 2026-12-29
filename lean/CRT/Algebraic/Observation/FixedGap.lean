module

public import CRT.Algebraic.Observation.FieldCone

/-!
# No product saving at the benchmark guard
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Monitor
open Matrix Module
open scoped InnerProductSpace
variable {n k l : ℕ} {J A D : Sq n} {M W : Table n} {a b τ ε r : ℝ}
open LinearMap ProjectiveProductPrograms

/-- Even one saved product forces an unsafe field direction in this
rectangle of tolerances and caps. The rejection needs no retention premise. -/
theorem fixedGap (t : Rotation J) (realJ : ∀ x, star (J *ᵥ x) = J *ᵥ star x)
    {p : TupleProgram (n+n) k Unit} (eq : polar n p = block A 1 D) (saving : k < n)
    (ht : 0 ≤ τ) (he : 0 ≤ ε) (cut : 5/8 ≤ τ+ε) (w : b < a)
    (cap : r ≤ 2*b + 251/1000*(a-b)) :
    ¬ ∀ W, Near (polar n p) W ε → Contract W J l a b τ r := by
  intro pass
  rw [eq] at pass
  obtain ⟨sa,sd,rank⟩ := ofProgram eq
  let K := ker (block A 1 D).mulVecLin
  have d : K ≠ ⊥ := by
    intro z
    have m := (block A 1 D).mulVecLin.finrank_range_add_finrank_ker
    change (block A 1 D).rank + finrank ℂ K = _ at m
    rw [z,finrank_bot,Module.finrank_pi,Fintype.card_sum,Fintype.card_fin] at m
    omega
  obtain ⟨v,h,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot d
  apply (wirePartner t realJ sa sd).gap
  · refine ⟨WithLp.toLp 2 v,?_,fun u => nz (congrArg WithLp.ofLp u)⟩
    change (block A 1 D) *ᵥ v = 0 at h
    change WithLp.toLp 2 (star ((block A 1 D) *ᵥ v)) = (0 : Wires n)
    simp [h]
  intro z hz
  obtain ⟨x,y,rfl⟩ := unpack z
  rw [reflect_norm] at hz
  have u : 0 ≤ size x y := norm_nonneg _
  have q : response (block A 1 D) x y ≤ (τ+ε)*size x y := by
    apply le_trans _ (mul_le_mul_of_nonneg_right cut u)
    change response (block A 1 D) x y ^2 ≤ 25/64*size x y ^2 at hz
    nlinarith
  obtain ⟨W,e,c⟩ := moveToCut ht he x y q
  have g := (pass W e).2 x y c
  rw [split t] at g
  rw [costly_sq t,show ‖pack x y‖^2 = _ from size_sq x y]
  have m := mul_le_mul_of_nonneg_right cap (show 0 ≤ energy x + energy y by
    rw [← size_sq]; positivity)
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr w)).mp
  linear_combination g/2 + m/2

/-- The three-slot purchase fails for all legal complex programs. -/
theorem threeSlot {p : TupleProgram (4+4) 3 Unit} {A D : Sq 4}
    (eq : polar 4 p = block A 1 D) :
    ¬ ∀ W, Near (polar 4 p) W (1/8) → Contract W (quarter 2) 2 5 1 (1/2) 3 := by
  apply fixedGap (quarterRotation 2) _ eq <;> try norm_num
  intro x
  funext i
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin (2+2)).surjective i
  rw [Pi.star_apply,quarter_apply,quarter_apply]
  cases i <;> simp

end Incidence.Pure.Monitor
