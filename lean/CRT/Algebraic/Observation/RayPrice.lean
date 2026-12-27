module

public import CRT.Algebraic.Observation.RayEquality

/-!
# Inclusive budget in a finite marked pool
A permitted embedding provides the upper certificate. Every subset,
even with additional available scales, faces the same lower bound.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three.Design
open Recovery
variable {I : Type} [Fintype I] {δ ε : ℝ}

/-- Existence of an estimator on the entire marked signal space. -/
def Can (v : I → Plane) (δ ε : ℝ) :=
  ∃ F, Risk (Recovery.stack (X := Signal) (Y := fun _ : I => ℂ)
    (fun i => instrument (v i)) Finset.univ) δ ε F

omit [Fintype I] in
/-- A permitted choice of labelled batches at unit price. -/
def InBudget (v : I → ℝ) (ok : Finset I → Prop) (B : ℕ) (δ ε : ℝ) :=
  ∃ s : Finset I, ok s ∧ s.card ≤ B ∧ Can (rays (fun i : s => v i.val)) δ ε

omit [Fintype I] in
/-- Extra offers cannot improve the price if the design is available. -/
theorem batchPrice [DecidableEq I] (v : I → ℝ) (a : ∀ i, v i ∈ Set.Icc (0 : ℝ) 2)
    (ok : Finset I → Prop) (k B : ℕ) (e : Labels k ↪ I)
    (avail : ∀ i, v (e i) = design k i) (allow : ok (Finset.univ.image e))
    (hd : 0 < δ) (he : 0 < ε) (eq : (δ/ε)^2 = 288*k) :
    InBudget v ok B δ ε ↔ 111*k ≤ B := by
  constructor
  · rintro ⟨s,_,p,f⟩
    have h := (robust _ hd he).mp f
    rw [eq] at h
    have t := necessary_batches _ (fun i : s => a i.val) k h
    rw [Fintype.card_coe] at t
    exact t.trans p
  intro le
  refine ⟨_,allow,?_,(robust _ hd he).mpr ?_⟩
  · rw [Finset.card_image_of_injective _ e.injective,Finset.card_univ,count_design]
    exact le
  rw [eq,batches_clear]
  intro u
  rw [← Finset.sum_subtype (Finset.univ.image e) (fun _ => Iff.rfl)
    (fun i => power (v i) u),Finset.sum_image e.injective.injOn]
  simp_rw [avail]
  exact (batches_clear _ _).mp (primal k) u

end Incidence.Three.Design
