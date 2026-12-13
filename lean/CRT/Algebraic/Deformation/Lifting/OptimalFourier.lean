module

public import CRT.Algebraic.Deformation.Lifting.FourierInverse

@[expose] public section

namespace Incidence.BilinearTensor.Fourier

open ProductWitnessTangent ProjectiveProductPrograms Matrix Filter Topology
noncomputable section

variable {n : ℕ}

namespace Optimal

/-- Exact minimizers at arbitrary diverging integer heights give examples.
The classification below only requires saturation, not minimization. -/
theorem attained (hn : 2 ≤ n) (H : ℕ → ℕ) (hH : Tendsto H atTop atTop) :
    ∃ s : Optimal n, s.height = H ∧ ∀ i, s.E i = fullError n (H i) := by
  choose p hp he using fun i => boundedSlotError_attained (H i) (encodeTensor n (truncatedTensor n))
  refine ⟨⟨hn,H,p,hH,hp,?_⟩,rfl,fun i => (he i).symm⟩
  apply ((full_error_limit n hn).comp hH).congr
  intro i
  exact congrArg ((H i:ℝ)^(3*(n:ℝ)/(n-1 : ℝ)) * ·) (he i)

variable (s : Optimal n)

/-- A single extraction works simultaneously for both readouts and all
pivots. Every convergent extraction of the nodes and weights works. -/
theorem asymptotic_fourier :
    ∃ c : s.Correction, (∀ᶠ i in atTop, Realizes (s.prog i) (c.A i) (s.M i) c.K) ∧
      (∃ φ z a, c.Cluster φ z a) ∧
      ∀ φ z a, c.Cluster φ z a →
        Function.Injective z ∧ (∀ i j, z i ^ n = z j ^ n) ∧
        (∀ j, ‖z j‖ = 1 ∧ ‖a j‖ = 1 ∧ a j * z j ^ (n-1) = 1) ∧
        (∀ j, Tendsto (fun i => c.pivot (φ i) j) atTop (𝓝 1)) ∧
        Tendsto (c.W ∘ φ) atTop (𝓝 (nodeMatrix z)) ∧
        Tendsto (c.rawRows ∘ φ) atTop (𝓝 (nodeMatrix z)) ∧
        Tendsto (fun i => readoutScale s.size (c.A (φ i)) (s.U (φ i)) (s.r (φ i)))
          atTop (𝓝 (inverseNodes z)) ∧
        Tendsto (fun i => readoutScale s.size (c.A (φ i)) (c.A (φ i))⁻¹ (s.r (φ i)))
          atTop (𝓝 (inverseNodes z)) := by
  obtain ⟨c,hc⟩ := s.exists_correction
  refine ⟨c,hc,c.extract,fun φ z a h => ?_⟩
  obtain ⟨hu,hi,hp,_⟩ := h.rigidity
  exact ⟨hi,hp,hu,h.pivot_limit,h.rows.1,h.rows.2,h.inverses⟩

end Optimal
end
end Incidence.BilinearTensor.Fourier
