module

public import CRT.Algebraic.Observation.FixedRisk
public import CRT.Algebraic.Observation.MetricColumns

/-!
# Buying a fixed recovery tolerance
Labels may carry different output spaces. An offer occurs at most once
per label. Repeated measurements have separate labels and separate prices.
-/

@[expose] public section
noncomputable section
namespace Incidence.Recovery
variable {I X : Type} {Y : I → Type}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℂ (Y i)]
  (D : ∀ i, X →ₗ[ℂ] Y i)

/-- Stack a labelled subset with the orthogonal sum metric. -/
def stack (s : Finset I) : X →ₗ[ℂ] PiLp 2 (fun i : s => Y i.val) :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp (LinearMap.pi fun i : s => D i.val)

/-- Quadratic form of the purchased Gram operator. -/
theorem energy (s : Finset I) (x : X) :
    ‖stack D s x‖^2 = ∑ i ∈ s, ‖D i x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact (Finset.sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl)
    (fun i => ‖D i x‖^2)).symm

/-- Permission and the inclusive budget apply to the entire labelled set. -/
def Buys (ok : Finset I → Prop) (price : I → ℝ) (B δ ε : ℝ) :=
  ∃ s : Finset I, ok s ∧ (∑ i ∈ s, price i) ≤ B ∧ ∃ F, Risk (stack D s) δ ε F

variable [FiniteDimensional ℂ X] {δ ε : ℝ}

/-- The finite family of permitted affordable subsets can be tested
individually. An empty feasible family means impossibility. -/
theorem decision (ok : Finset I → Prop) (price : I → ℝ) (B : ℝ)
    (hd : 0 < δ) (he : 0 < ε) :
    Buys D ok price B δ ε ↔ ∃ s : Finset I, ok s ∧ (∑ i ∈ s, price i) ≤ B ∧
      ∀ x, (δ/ε)^2 * ‖x‖^2 ≤ ∑ i ∈ s, ‖D i x‖^2 := by
  simp only [Buys,feasible _ hd he,Floor,energy]

omit [FiniteDimensional ℂ X] in
/-- A nonempty feasible family in a finite pool attains its least price.
Even nonmonotone permissions are allowed. -/
theorem leastPrice [Fintype I] (ok : Finset I → Prop) (price : I → ℝ)
    (δ ε : ℝ) : (¬ ∃ B, Buys D ok price B δ ε) ∨
    ∃ p, IsLeast {B | Buys D ok price B δ ε} p := by
  classical
  by_cases h : ∃ B, Buys D ok price B δ ε
  · obtain ⟨_,s,a,_,f⟩ := h
    let P := fun t => ok t ∧ ∃ F, Risk (stack D t) δ ε F
    let c := fun t : Finset I => ∑ i ∈ t, price i
    obtain ⟨t,m,b⟩ := (Finset.univ.filter P).exists_min_image c
      ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,f⟩⟩
    obtain ⟨_,u,v⟩ := Finset.mem_filter.mp m
    refine .inr ⟨c t,⟨t,u,le_rfl,v⟩,?_⟩
    rintro B ⟨l,w,q,r⟩
    exact (b l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,r⟩)).trans q
  exact .inl h

end Incidence.Recovery
