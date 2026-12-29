module

public import CRT.Algebraic.Observation.MonitorBank

/-!
# How many products replace a wire adapter?

Above half dimension the projected kernel contains a vector and
its conjugate quarter turn. Polar symmetry reverses their two
cross terms. Thus even an enlarged bank may still pay the full
identity-wiring price.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Monitor
open Module Matrix LinearMap
variable {n k : ℕ} {A J : Sq n} {a b r : ℝ}

/-- A real-linear matching constraint on two copies of a large complex source
leaves a nonzero pair. No injectivity of the projection is required. -/
theorem paired {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (X : V →ₗ[ℂ] (Fin n → ℂ)) (L : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ))
    (g : n < 2*finrank ℂ V) :
    ∃ u v, (u,v) ≠ (0,0) ∧ X v = L (X u) := by
  let := Module.compHom V (algebraMap ℝ ℂ)
  let : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V
  let : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  let Z := X.restrictScalars ℝ
  let T := Z.comp (LinearMap.snd ℝ V V) - L.comp (Z.comp (LinearMap.fst ℝ V V))
  have p : ¬ Function.Injective T := by
    intro h
    have d := finrank_le_finrank_of_injective h
    rw [finrank_prod,← finrank_mul_finrank ℝ ℂ V,
      ← finrank_mul_finrank ℝ ℂ (Fin n → ℂ),Complex.finrank_real_complex,
      Module.finrank_pi,Fintype.card_fin] at d
    omega
  obtain ⟨w,h,e⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt ker_eq_bot.mp p)
  exact ⟨w.1,w.2,e,sub_eq_zero.mp (mem_ker.mp h)⟩

private theorem cost (t : Rotation J) (x : Fin n → ℂ) :
    loss J a b x (-(A *ᵥ x)) = (a+b)*(energy x + energy (-(A *ᵥ x))) +
      2*(a-b)*(star (J *ᵥ x) ⬝ᵥ A *ᵥ x).re := by
  have e : energy (-(A *ᵥ x) - J *ᵥ x) = energy (-(A *ᵥ x)) + energy (J *ᵥ x) +
      2*(star (J *ᵥ x) ⬝ᵥ A *ᵥ x).re := by
    rw [dotProduct_comm]
    unfold energy dotProduct
    rw [Complex.re_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply,Pi.neg_apply,Pi.star_apply,Complex.sq_norm,Complex.normSq_sub,
      neg_mul,Complex.neg_re,Complex.star_def]
    ring
  rw [split t,e,t.iso]
  ring

/-- At identity wiring, every strict improvement over the midpoint
requires at least three slots per four mixed coordinates. -/
theorem extraLower (t : Rotation J)
    (realJ : ∀ x, star (J *ᵥ x) = J *ᵥ star x)
    (p : Attained J 1 k a b r) (l : r < a+b) : 3*n ≤ 4*k := by
  obtain ⟨P,A,D,z,cap⟩ := p
  let K := ker (block A 1 D).mulVecLin
  let X := (LinearMap.funLeft ℂ ℂ (Sum.inl : Fin n → Fin n ⊕ Fin n)).domRestrict K
  have eq (u : K) : u.val = Sum.elim (X u) (-(A *ᵥ X u)) := by
    have h : block A 1 D *ᵥ u.val = 0 := mem_ker.mp u.property
    let y := u.val ∘ Sum.inr
    have e : u.val = Sum.elim (X u) y := by funext i; cases i <;> rfl
    rw [e,block,fromBlocks_mulVec,one_mulVec] at h
    have g : A *ᵥ X u + y = 0 := funext fun i => congrFun h (.inl i)
    exact e.trans (congrArg (Sum.elim (X u)) (eq_neg_of_add_eq_zero_right g))
  have h (u : K) := cap (X u) (-(A *ᵥ X u)) (by
    rw [← eq u]; exact mem_ker.mp u.property)
  by_contra! q
  have f := ofProgram z
  have g : n < 2*finrank ℂ K := by
    have d := (block A 1 D).mulVecLin.finrank_range_add_finrank_ker
    change (block A 1 D).rank + finrank ℂ K = _ at d
    simp only [Module.finrank_pi,Fintype.card_sum,Fintype.card_fin] at d
    have := f.2.2
    omega
  let L := (starL' ℝ (A := Fin n → ℂ)).toLinearEquiv.toLinearMap.comp
    (J.mulVecLin.restrictScalars ℝ)
  obtain ⟨u,v,nz,e⟩ := paired X L g
  change X v = star (J *ᵥ X u) at e
  have e' : star (J *ᵥ X v) = -X u := by
    rw [e,realJ,star_star,t.twice]
  have ne : X u ≠ 0 := by
    have aux (w : K) (a : X w = 0) : w = 0 := by
      apply Subtype.ext
      rw [eq w,a,mulVec_zero,neg_zero]
      funext i
      cases i <;> rfl
    intro a
    exact nz (Prod.ext (aux u a) (aux v (by rw [e,a,mulVec_zero,star_zero])))
  have m : 0 < energy (X u) := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,Finset.mem_univ _,pow_pos (norm_pos_iff.mpr hi) _⟩
  have w := add_le_add (h u) (h v)
  rw [cost t,cost t,e',← e,neg_dotProduct,Complex.neg_re,
    f.1.dotProduct_mulVec_comm (x := X u) (y := X v)] at w
  have nn (x : Fin n → ℂ) : 0 ≤ energy x := by unfold energy; positivity
  have d : 0 < energy (X u) + energy (-(A *ᵥ X u)) +
      (energy (X v) + energy (-(A *ᵥ X v))) :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg m (nn _)) (add_nonneg (nn _) (nn _))
  linarith [mul_lt_mul_of_pos_right l d]

end Incidence.Pure.Monitor
