module

public import CRT.Algebraic.Deformation.Lifting.BoundaryComposition

@[expose] public section

namespace Incidence.Linearized.OperatorRelation

open scoped ENNReal

/-- The price is the infimum over actual lifts of the prescribed ports.
An empty lift fibre has price infinity. -/
noncomputable def boundaryPrice (L : Port P → Port Q → Type*)
    (cost : ∀ p q, L p q → ℝ≥0∞) : Port P → Port Q → ℝ≥0∞ :=
  fun p q => ⨅ x : L p q, cost p q x

theorem boundaryPrice_eq_top_of_empty (L : Port P → Port Q → Type*)
    (cost : ∀ p q, L p q → ℝ≥0∞) (p : Port P) (q : Port Q) [IsEmpty (L p q)] :
    boundaryPrice L cost p q = ⊤ := by
  simp [boundaryPrice]

theorem boundaryPrice_lt_top_iff (L : Port P → Port Q → Type*)
    (cost : ∀ p q, L p q → ℝ≥0∞) (p : Port P) (q : Port Q)
    (hcost : ∀ x, cost p q x < ⊤) :
    boundaryPrice L cost p q < ⊤ ↔ Nonempty (L p q) := by
  constructor
  · intro h
    by_contra! he
    let _ : IsEmpty (L p q) := he
    have htop := boundaryPrice_eq_top_of_empty L cost p q
    exact (lt_irrefl ⊤) (htop ▸ h)
  · rintro ⟨x⟩
    exact (iInf_le (cost p q) x).trans_lt (hcost x)

/-- The seam is charged once and the two sides are priced independently
after fixing its state and force. -/
noncomputable def pricedGlue [Neg Q] (seam : Port Q → ℝ≥0∞)
    (R : Port P → Port Q → ℝ≥0∞) (S : Port Q → Port T → ℝ≥0∞) :
    Port P → Port T → ℝ≥0∞ :=
  fun p t => ⨅ q, R p q + seam q + S (reverseForce q) t

theorem boundaryPrice_glue [Neg Q] (seam : Port Q → ℝ≥0∞)
    (L : Port P → Port Q → Type*) (R : Port Q → Port T → Type*)
    (l : ∀ p q, L p q → ℝ≥0∞) (r : ∀ q t, R q t → ℝ≥0∞) :
    boundaryPrice (fun p t => Σ q : Port Q, L p q × R (reverseForce q) t)
      (fun p t x => l p x.1 x.2.1 + seam x.1 + r (reverseForce x.1) t x.2.2) =
      pricedGlue seam (boundaryPrice L l) (boundaryPrice R r) := by
  funext p t
  simp only [boundaryPrice,pricedGlue,iInf_sigma,iInf_prod]
  apply iInf_congr
  intro q
  simp_rw [ENNReal.iInf_add, ENNReal.add_iInf]

theorem pricedGlue_assoc [Neg Q] [Neg T]
    (qCost : Port Q → ℝ≥0∞) (tCost : Port T → ℝ≥0∞)
    (R : Port P → Port Q → ℝ≥0∞) (S : Port Q → Port T → ℝ≥0∞)
    (U : Port T → Port V → ℝ≥0∞) :
    pricedGlue tCost (pricedGlue qCost R S) U =
      pricedGlue qCost R (pricedGlue tCost S U) := by
  funext p v
  simp only [pricedGlue]
  simp_rw [ENNReal.iInf_add, ENNReal.add_iInf]
  rw [iInf_comm]
  exact iInf_congr fun q => iInf_congr fun t => by ac_rfl

/-- The zero-seam identity price follows the existing force-reversing wire. -/
noncomputable def pricedWire [InvolutiveNeg P] (p q : Port P) : ℝ≥0∞ :=
  by classical exact if wire p q then 0 else ⊤

@[simp] theorem pricedGlue_wire [InvolutiveNeg Q] (R : Port P → Port Q → ℝ≥0∞) :
    pricedGlue (fun _ => 0) R pricedWire = R := by
  classical
  funext p t
  simp only [pricedGlue,add_zero]
  apply le_antisymm
  · exact (iInf_le _ t).trans_eq (by simp [pricedWire,wire])
  · apply le_iInf
    intro q
    by_cases h : q = t
    · simp [h,pricedWire,wire]
    · have hw : ¬ wire (reverseForce q) t := by simpa [wire] using h
      simp [pricedWire,hw]

@[simp] theorem wire_pricedGlue [InvolutiveNeg P] (R : Port P → Port Q → ℝ≥0∞) :
    pricedGlue (fun _ => 0) pricedWire R = R := by
  classical
  funext p t
  simp only [pricedGlue,add_zero]
  apply le_antisymm
  · exact (iInf_le _ (reverseForce p)).trans_eq (by simp [pricedWire,wire])
  · apply le_iInf
    intro q
    by_cases h : reverseForce p = q
    · subst q
      simp [pricedWire,wire]
    · have hw : ¬ wire p q := h
      simp [pricedWire,hw]

/-- Charge only the magnitude of the common state, independently of
the force orientation on the seam. -/
noncomputable def squaredSeam [Norm V] (q : Port V) : ℝ≥0∞ :=
  ENNReal.ofReal (‖q.1‖^2)

/-- For exposed Schur blocks with no other private lift, the composed
price is exactly the infimum of squared seam state over force-balanced
actual lifts. -/
theorem pricedGlue_exposed [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (A : P →ₗ[ℝ] P) (D : Q →ₗ[ℝ] Q) (B : V →ₗ[ℝ] P) (E : V →ₗ[ℝ] Q)
    (C F : V →ₗ[ℝ] V) (p : Port P) (q : Port Q) :
    pricedGlue squaredSeam
      (boundaryPrice (fun p v => PLift (exposed A B C p v)) (fun _ _ _ => 0))
      (boundaryPrice (fun v q => PLift (exposed D E F q v)) (fun _ _ _ => 0)) p q =
    ⨅ v : {v : V // (LinearMap.adjoint B p.1+C v)+(LinearMap.adjoint E q.1+F v) = 0 ∧
      B v+A p.1 = p.2 ∧ E v+D q.1 = q.2}, ENNReal.ofReal (‖v.val‖^2) := by
  rw [← boundaryPrice_glue]
  unfold boundaryPrice
  apply le_antisymm
  · apply le_iInf
    intro v
    let f := LinearMap.adjoint B p.1+C v.val
    have hright : LinearMap.adjoint E q.1+F v.val = -f :=
      eq_neg_of_add_eq_zero_left (by simpa [f,add_comm] using v.property.1)
    let x : Σ w : Port V, PLift (exposed A B C p w) ×
        PLift (exposed D E F q (reverseForce w)) :=
      ⟨(v.val,f), ⟨⟨v.property.2.1,rfl⟩⟩, ⟨⟨v.property.2.2,hright⟩⟩⟩
    simpa [x,squaredSeam] using
      (iInf_le (fun x : Σ w : Port V, PLift (exposed A B C p w) ×
        PLift (exposed D E F q (reverseForce w)) => 0 + squaredSeam x.1 + 0) x)
  · apply le_iInf
    rintro ⟨⟨v,f⟩,⟨hl⟩,⟨hr⟩⟩
    have hforce : (LinearMap.adjoint B p.1+C v)+(LinearMap.adjoint E q.1+F v) = 0 := by
      have hleft : LinearMap.adjoint B p.1+C v = f := hl.2
      have hright : LinearMap.adjoint E q.1+F v = -f := hr.2
      rw [hleft,hright,add_neg_cancel]
    change _ ≤ 0 + ENNReal.ofReal (‖v‖^2) + 0
    rw [zero_add,add_zero]
    exact (iInf_le (fun w : {w : V // (LinearMap.adjoint B p.1+C w)+(LinearMap.adjoint E q.1+F w) = 0 ∧
        B w+A p.1 = p.2 ∧ E w+D q.1 = q.2} => ENNReal.ofReal (‖w.val‖^2))
        ⟨v,hforce,hl.1,hr.1⟩)

/-- Finite price for the exposed Schur composition is exactly attainment
at the prescribed external state and force. -/
theorem pricedGlue_exposed_lt_top_iff [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [FiniteDimensional ℝ Q] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (A : P →ₗ[ℝ] P) (D : Q →ₗ[ℝ] Q) (B : V →ₗ[ℝ] P) (E : V →ₗ[ℝ] Q)
    (C F : V →ₗ[ℝ] V) (p : Port P) (q : Port Q) :
    pricedGlue squaredSeam
      (boundaryPrice (fun p v => PLift (exposed A B C p v)) (fun _ _ _ => 0))
      (boundaryPrice (fun v q => PLift (exposed D E F q v)) (fun _ _ _ => 0)) p q < ⊤ ↔
    (Schur.system (Schur.externalBlocks A D) (Schur.interfaceBlocks B E) (C+F)).Attains
      (WithLp.toLp 2 (p.1,q.1)) (WithLp.toLp 2 (p.2,q.2)) := by
  rw [← boundaryPrice_glue, boundaryPrice_lt_top_iff, ← glue_exposed_iff]
  · constructor
    · rintro ⟨⟨v,⟨hl⟩,⟨hr⟩⟩⟩
      exact ⟨v,hl,hr⟩
    · rintro ⟨v,hl,hr⟩
      exact ⟨⟨v,⟨hl⟩,⟨hr⟩⟩⟩
  · intro w
    simp [squaredSeam]

/-- A genuinely coupled squared objective cannot be priced from two
private costs and a fixed seam charge. The objective is positive definite. -/
theorem coupled_objective_nonnegative (x y : ℝ) :
    0 ≤ x^2+y^2+x*y := by
  nlinarith [sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]

theorem coupled_objective_not_additive :
    ¬ ∃ (l r : ℝ → ℝ) (seam : ℝ), ∀ x y, x^2+y^2+x*y = l x+seam+r y := by
  rintro ⟨l,r,seam,h⟩
  have h₀ := h 0 0
  have h₁ := h 1 0
  have h₂ := h 0 1
  have h₃ := h 1 1
  norm_num at h₀ h₁ h₂ h₃
  linarith

end Incidence.Linearized.OperatorRelation
