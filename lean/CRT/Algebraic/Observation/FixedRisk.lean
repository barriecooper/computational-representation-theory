module

public import CRT.Algebraic.Observation.SharpRecovery

/-!
# Recovery on a fixed signal space
The signal ranges over all of X, even if this purchase loses directions.
Use feasible for positive radii and noiseless for exact data.
-/

@[expose] public section
noncomputable section
namespace Incidence.Recovery
variable {K X Y : Type} [RCLike K] [NormedAddCommGroup X] [InnerProductSpace K X]
  [NormedAddCommGroup Y] [InnerProductSpace K Y]
  (D : X →ₗ[K] Y) {δ ε : ℝ}

/-- Uniform squared lower frame inequality on the entire source. -/
def Floor (τ : ℝ) := ∀ x, τ * ‖x‖^2 ≤ ‖D x‖^2

/-- Scaling an invisible direction rules out any finite error. -/
theorem necessary (hd : 0 ≤ δ) (h : ∃ F, Risk D δ ε F) : Function.Injective D := by
  obtain ⟨F,h⟩ := h
  rw [injective_iff_map_eq_zero]
  intro x k
  by_contra ne
  let t := (|ε|+1)/‖x‖
  have ht : 0 < t := by unfold t; positivity
  have m := opposite h ((t : K) • x) (by simp [k,hd])
  rw [norm_smul,RCLike.norm_ofReal,abs_of_pos ht,show t * ‖x‖ = |ε|+1 from
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ne)] at m
  linarith [le_abs_self ε]

variable [FiniteDimensional K X]

private theorem achieve (hi : Function.Injective D) (he : 0 ≤ ε)
    (ok : ∀ σ, Least D σ → δ / σ ≤ ε) : ∃ F, Risk D δ ε F := by
  rcases subsingleton_or_nontrivial X with s|s
  · exact ⟨_,fun x y a => (singleton (D := D) δ x y a).trans he⟩
  obtain ⟨σ,h⟩ := exists_least D hi
  exact ⟨_,fun x y a => (upper h δ x y a).trans (ok σ h)⟩

/-- Exact data require injectivity, even for a large finite tolerance. -/
theorem noiseless (he : 0 ≤ ε) :
    (∃ F, Risk D 0 ε F) ↔ Function.Injective D :=
  ⟨necessary D le_rfl,fun hi => achieve D hi he (by simp [he])⟩

/-- Positive noise precludes perfect recovery on a nonzero signal space. -/
theorem perfect [Nontrivial X] (hd : 0 < δ) : ¬ ∃ F, Risk D δ 0 F := by
  intro h
  obtain ⟨σ,s⟩ := exists_least D (necessary D hd.le h)
  obtain ⟨F,f⟩ := h
  exact (div_pos hd s.pos).not_ge (lower s hd.le f)

/-- Exact decision with arbitrary estimators. The reverse implication
uses the range projection and inverse, or zero on the singleton. -/
theorem feasible (hd : 0 < δ) (he : 0 < ε) :
    (∃ F, Risk D δ ε F) ↔ Floor D ((δ/ε)^2) := by
  have pos := div_pos hd he
  constructor
  · intro h
    rcases subsingleton_or_nontrivial X with s|s
    · intro x; simp [Subsingleton.elim x 0]
    obtain ⟨σ,m⟩ := exists_least D (necessary D hd.le h)
    obtain ⟨F,f⟩ := h
    have le : δ/ε ≤ σ := (div_le_iff₀ he).mpr (by
      rw [mul_comm]; exact (div_le_iff₀ m.pos).mp (lower m hd.le f))
    intro x
    rw [← mul_pow]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr
      ((mul_le_mul_of_nonneg_right le (norm_nonneg x)).trans (m.lower x))
  intro f
  have bound (x) : δ/ε * ‖x‖ ≤ ‖D x‖ := by
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _),mul_pow]
    exact f x
  apply achieve D _ he.le
  · intro σ m
    obtain ⟨x,u,v⟩ := m.attained
    have b := bound x
    rw [u,mul_one,v] at b
    rw [div_le_iff₀ m.pos,mul_comm]
    exact (div_le_iff₀ he).mp b
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra n
  have := (mul_pos pos (norm_pos_iff.mpr n)).trans_le (bound x)
  simp [hx] at this

end Incidence.Recovery
