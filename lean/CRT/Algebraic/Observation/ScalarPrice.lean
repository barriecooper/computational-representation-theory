module

public import CRT.Algebraic.Observation.RealProbe

/-!
# Optimal recovery among all fixed lists of bounded real probes
The lower certificate applies without group closure. The upper
certificate still buys complete batches, now at six readings each.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three.Design
open Recovery
variable {I : Type} [Fintype I] {δ ε : ℝ}

/-- Apply the generic trace certificate to the actual marked operator. -/
theorem test_bound (v : I → Plane) {τ : ℝ} (h : Clears v τ) :
    τ ≤ ∑ i, meanResponse (v i) := by
  let D : ∀ _ : I, Signal →ₗ[ℂ] ℂ := fun i => instrument (v i)
  apply dual (X := Signal) (Y := fun _ : I => ℂ) D ensemble (s := Finset.univ)
  intro x
  obtain ⟨u,rfl⟩ := encode.surjective x
  rw [encoded,energy]
  simp only [D,instrument,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  exact h u

/-- An all-design ceiling under a scalar budget. -/
theorem reading_bound (v : I → Plane) (a : ∀ i, Admissible (v i))
    {τ : ℝ} (h : Clears v τ) : 37 * τ ≤ 16 * Fintype.card I := by
  have t := (test_bound v h).trans (Finset.sum_le_sum (fun i _ => scalar_cap _ (a i)))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at t
  linarith

/-- Every permutation of an allowed seed meets the scalar restriction. -/
theorem admissible_ray (s : ℝ) (a : s ∈ Set.Icc (0 : ℝ) 2) (g : G) :
    Admissible (act g (ray s)) := by
  have re (j : Fin 3) : ((xyz (ray s) j).re : ℂ) = xyz (ray s) j := by
    fin_cases j <;> simp [xyz,ray]
  refine ⟨(xyz (ray s) (g⁻¹ 0)).re,(xyz (ray s) (g⁻¹ 1)).re,by rw [re,re];rfl,?_⟩
  have e : mass (act g (ray s)) = mass (ray s) := by
    simp only [mass,permute]
    exact Equiv.sum_comp g⁻¹ (fun i => ‖xyz (ray s) i‖^2)
  rw [e,show ray s = ![((0 : ℝ) : ℂ),(s : ℂ)] by simp [ray],real_mass]
  nlinarith [a.1,a.2]

/-- Exactly the achievable inclusive budgets, quantifying over all finite
label types, all real probe lists and all reconstruction functions. -/
theorem scalarPrice (k B : ℕ) (hd : 0 < δ) (he : 0 < ε) (eq : (δ/ε)^2 = 288*k) :
    (∃ (J : Type) (_ : Fintype J) (v : J → Plane),
      (∀ i, Admissible (v i)) ∧ Fintype.card J ≤ B ∧ Can v δ ε) ↔ 666*k ≤ B := by
  constructor
  · rintro ⟨J,f,v,a,n,h⟩
    have g := (robust _ hd he).mp h
    rw [eq] at g
    have t := reading_bound v a g
    have : 666*(k : ℝ) ≤ Fintype.card J := by linarith
    exact le_trans (by exact_mod_cast this) n
  intro m
  refine ⟨Labels k × G,inferInstance,rays (design k),
    fun p => admissible_ray _ (legal_design k p.1) _,?_,(robust _ hd he).mpr ?_⟩
  · have g : Fintype.card G = 6 := by rw [Fintype.card_perm,Fintype.card_fin];decide
    rw [Fintype.card_prod,count_design,g];omega
  rw [eq]
  exact primal k

end Incidence.Three.Design
