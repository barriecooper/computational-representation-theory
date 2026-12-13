module

public import CRT.Homological.Quivers.Results.Diamond.JetTor
public import CRT.Algebraic.Deformation.Lifting.PencilPresentation
import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

namespace Incidence.DiamondRepresentation.Terminal.Presentation

open Polynomial CategoryTheory CategoryTheory.MonoidalCategory BilinearTensor
noncomputable section

variable {ι : Type} [Fintype ι]

/-- A jet at a different centre has zero first Tor with a cyclic block. -/
theorem away_kernel (z w : ℂ) (h : z ≠ w) (e m : ℕ) :
    Ann (uniformizer w ^ e) (Jet z m) = ⊥ := by
  have hc : IsCoprime (uniformizer z ^ m) (uniformizer w ^ e) :=
    (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h))).pow
  apply eq_bot_iff.mpr
  intro y hy
  obtain ⟨p,rfl⟩ := (Ideal.span {uniformizer z ^ m}).mkQ_surjective y
  exact (modFactor_zero _ _).mpr (hc.dvd_of_dvd_mul_left ((ann_mod _ _ _).mp hy))

def jetProfile (e : ι → ℕ) (m : ℕ) := ∑ i, min (e i) m

theorem jetProfile_dimension (z : ℂ) (e : ι → ℕ) (m : ℕ) :
    Module.finrank ℂ (∀ i, Jet z (min (e i) m)) = jetProfile e m := by
  let (i : ι) : Module.Finite ℂ (Jet z (min (e i) m)) :=
    ((monic_X_sub_C z).pow _).finite_quotient
  rw [Module.finrank_pi_fintype]
  simp [jetProfile,jet_dimension]

private theorem count_true (p : ι → Prop) [DecidablePred p] :
    (∑ i, if p i then 1 else 0 : ℕ) = (Finset.univ.filter p).card := by simp

theorem profile_step (e : ι → ℕ) (m : ℕ) :
    jetProfile e (m+1) = jetProfile e m + (Finset.univ.filter fun i => m < e i).card := by
  rw [jetProfile,jetProfile,← count_true,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> omega

theorem profile_recovers_blocks (e : ι → ℕ) (m : ℕ) :
    (Finset.univ.filter fun i => e i = m+1).card =
      (jetProfile e (m+1) - jetProfile e m) -
      (jetProfile e (m+2) - jetProfile e (m+1)) := by
  have he : (Finset.univ.filter fun i => m < e i).card =
      (Finset.univ.filter fun i => e i = m+1).card +
      (Finset.univ.filter fun i => m+1 < e i).card := by
    rw [← count_true,← count_true,← count_true,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> omega
  have h₁ := profile_step e m
  have h₂ := profile_step e (m+1)
  rw [h₂,Nat.add_sub_cancel_left,h₁,Nat.add_sub_cancel_left,he,Nat.add_sub_cancel]

theorem profile_saturated (e : ι → ℕ) (m : ℕ) :
    jetProfile e m = ∑ i, e i ↔ ∀ i, e i ≤ m := by
  constructor
  · intro h i
    by_contra! hi
    exact (Finset.sum_lt_sum (s := Finset.univ) (f := fun j => min (e j) m) (g := e)
      (fun _ _ => min_le_left _ _) ⟨i,Finset.mem_univ _,by omega⟩).ne h
  · intro h
    exact Finset.sum_congr rfl fun i _ => min_eq_left (h i)

/-- For a specified cyclic decomposition, the comparison uses the presented
pencil in the first variable of Tor. -/
def pencilJetTor [DecidableEq ι] {κ : Type} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℂ) (z : ℂ) (e : ι → ℕ)
    (E : PencilCoker B ≃ₗ[ParameterRing] (∀ i, Jet z (e i))) (m : ℕ) :
    ((Tor' (ModuleCat ParameterRing) 1).obj (ModuleCat.of ParameterRing (PencilCoker B))).obj
      (ModuleCat.of ParameterRing (Jet z m)) ≅
      ModuleCat.of ParameterRing (∀ i, Jet z (min (e i) m)) :=
  ((Tor' (ModuleCat ParameterRing) 1).mapIso E.toModuleIso).app _ ≪≫ diagonalJetTor z e m

theorem jet_killed_iff (z : ℂ) (e m : ℕ) :
    (∀ y : Jet z e, uniformizer z ^ m • y = 0) ↔ e ≤ m := by
  constructor
  · intro h
    have hh := h (modFactor (uniformizer z ^ e) 1)
    rw [← map_smul,smul_eq_mul,mul_one,modFactor_zero] at hh
    have hd := natDegree_le_of_dvd hh (pow_ne_zero m (uniformizer_ne z))
    simpa [natDegree_pow,uniformizer] using hd
  · intro h y
    obtain ⟨p,rfl⟩ := (Ideal.span {uniformizer z ^ e}).mkQ_surjective y
    change _ • modFactor _ p = 0
    rw [← map_smul,smul_eq_mul,modFactor_zero]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _

theorem pencil_saturation [DecidableEq ι] {κ : Type} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℂ) (z : ℂ) (e : ι → ℕ)
    (E : PencilCoker B ≃ₗ[ParameterRing] (∀ i, Jet z (e i))) (m : ℕ) :
    jetProfile e m = ∑ i, e i ↔ aeval B (uniformizer z ^ m) = 0 := by
  rw [profile_saturated,← pencil_annihilator]
  constructor
  · intro h y
    apply E.injective
    rw [map_smul,map_zero]
    exact funext fun i => (jet_killed_iff z _ m).mpr (h i) (E y i)
  · intro h i
    apply (jet_killed_iff z _ m).mp
    intro x
    obtain ⟨y,hy⟩ := E.surjective (Pi.single i x)
    have he := congrArg E (h y)
    rw [map_smul,hy,map_zero] at he
    simpa using congrFun he i

theorem four_profiles :
    (fun m : Fin 4 => jetProfile ![1,1,1,1] (m.val+1)) = ![4,4,4,4] ∧
    (fun m : Fin 4 => jetProfile ![2,2] (m.val+1)) = ![2,4,4,4] ∧
    (fun m : Fin 4 => jetProfile ![3,1] (m.val+1)) = ![2,3,4,4] ∧
    (fun m : Fin 4 => jetProfile ![4] (m.val+1)) = ![1,2,3,4] := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;> norm_num [jetProfile,Fin.sum_univ_succ]

end
end Incidence.DiamondRepresentation.Terminal.Presentation
