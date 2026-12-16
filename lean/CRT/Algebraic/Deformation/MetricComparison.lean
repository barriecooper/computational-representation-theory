module

public import CRT.Algebraic.Deformation.InterfaceMetric

/-! # Quantitative transport through a morphism of interface problems -/

@[expose] public section
noncomputable section
namespace Incidence.Gluing.Comparison
variable {K X Y H U V W : Type} [RCLike K]
  [NormedAddCommGroup X] [InnerProductSpace K X] [FiniteDimensional K X]
  [NormedAddCommGroup U] [InnerProductSpace K U] [FiniteDimensional K U]
  [AddCommGroup Y] [Module K Y] [AddCommGroup V] [Module K V]
  [NormedAddCommGroup H] [InnerProductSpace K H]
  [NormedAddCommGroup W] [InnerProductSpace K W]
  {A : X →ₗ[K] Y} {D : X →ₗ[K] H} {B : U →ₗ[K] V} {E : U →ₗ[K] W}
  (f : Comparison A D B E)

/-- The exact loss under signal transport is the part the target can
repair using its extra homogeneous directions. -/
theorem loss (x : X) :
    ‖f.signal (residual A D x)‖^2 = ‖residual B E (f.state x)‖^2 +
      ‖f.signal (residual A D x) - residual B E (f.state x)‖^2 := by
  obtain ⟨u,h,e⟩ := (least A D x).1
  rw [← e,← f.match_eq]
  exact (least B E (f.state x)).2 _ (by rw [f.local_eq,h,f.local_eq])

theorem bound (b : ℝ) (hb : ∀ d ∈ D.range, ‖f.signal d‖ ≤ b * ‖d‖) (x : X) :
    ‖residual B E (f.state x)‖ ≤ b * ‖residual A D x‖ := by
  obtain ⟨u,_,e⟩ := (least A D x).1
  apply le_trans _ (hb _ ⟨u,e⟩)
  exact le_of_sq_le_sq (by rw [f.loss]; exact le_add_of_nonneg_right (sq_nonneg _))
    (norm_nonneg _)

/-- An isometric signal comparison may still lose norm. Equality detects
whether the transported minimizer already realizes the target minimum. -/
theorem isometric_iff (iso : ∀ d ∈ D.range, ‖f.signal d‖ = ‖d‖) (x : X) :
    ‖residual B E (f.state x)‖ = ‖residual A D x‖ ↔
    f.signal (residual A D x) = residual B E (f.state x) := by
  obtain ⟨u,_,e⟩ := (least A D x).1
  have a := iso _ ⟨u,e⟩
  constructor
  · intro h
    have t := f.loss x
    rw [a,h] at t
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  exact fun h => (congrArg norm h).symm.trans a

end Incidence.Gluing.Comparison
