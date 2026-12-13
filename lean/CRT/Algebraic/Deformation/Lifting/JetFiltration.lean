module

public import CRT.Algebraic.Deformation.Lifting.PrimaryJets
public import CRT.Homological.Quivers.Results.Diamond.JetProfile

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix Module DiamondRepresentation CategoryTheory DiamondRepresentation.Terminal.Presentation
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) (z : ℂ)

def jetNullity (m : ℕ) := finrank ℂ (pencilCycles B z m)

theorem jetNullity_eq (m : ℕ) :
    jetNullity B z m = finrank ℂ ((B.toLin' - z • 1)^m).ker := by
  rw [jetNullity,(pencilCycleEquiv B z m).finrank_eq,primaryJet,Module.End.genEigenspace_nat]

/-- Terminal vectors of chains of length at least m+1. -/
def jetLayer (m : ℕ) : Submodule ℂ (ι → ℂ) :=
  let F : Module.End ℂ (ι → ℂ) := B.toLin' - z • 1
  ((F^(m+1)).ker).map (F^m)

theorem jetLayer_step (m : ℕ) : jetLayer B z (m+1) ≤ jetLayer B z m := by
  let F : Module.End ℂ (ι → ℂ) := B.toLin' - z • 1
  rintro _ ⟨v,hv,rfl⟩
  refine ⟨F v,?_,?_⟩
  · change (F^(m+1)) (F v) = 0
    rw [← mul_apply_eq_comp,← pow_succ]
    exact hv
  · change (F^m) (F v) = (F^(m+1)) v
    rw [pow_succ,mul_apply_eq_comp]

theorem jetLayer_dimension (m : ℕ) :
    finrank ℂ (jetLayer B z m) + jetNullity B z m = jetNullity B z (m+1) := by
  let F : Module.End ℂ (ι → ℂ) := B.toLin' - z • 1
  let S := (F^(m+1)).ker
  let G := (F^m).domRestrict S
  have h : G.ker.map S.subtype = (F^m).ker := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact hv
    · intro hx
      have hs : x ∈ S := by
        change (F^(m+1)) x = 0
        rw [pow_succ',mul_apply_eq_comp,LinearMap.mem_ker.mp hx,map_zero]
      exact ⟨⟨x,hs⟩,hx,rfl⟩
  have hr : G.range = jetLayer B z m := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v.val,v.property,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,hv⟩,rfl⟩
  have hd := G.finrank_range_add_finrank_ker
  rw [hr,← Submodule.finrank_map_subtype_eq S G.ker,h] at hd
  rw [jetNullity_eq,jetNullity_eq]
  exact hd

theorem jet_increments (m : ℕ) :
    jetNullity B z (m+2) - jetNullity B z (m+1) ≤
      jetNullity B z (m+1) - jetNullity B z m := by
  have hd (k) : jetNullity B z (k+1) - jetNullity B z k = finrank ℂ (jetLayer B z k) := by
    rw [← jetLayer_dimension,Nat.add_sub_cancel]
  rw [hd (m+1),hd m]
  exact Submodule.finrank_mono (jetLayer_step B z m)

variable {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ → ℕ)
  (E : PencilCoker B ≃ₗ[ParameterRing] (∀ i, Jet z (e i)))

include E in
theorem jetNullity_profile (m : ℕ) : jetNullity B z m = jetProfile e m := by
  let f : pencilCycles B z m ≃ₗ[ParameterRing] (∀ i, Jet z (min (e i) m)) :=
    ((torKernel B.charmatrix.mulVecLin (pencilRelations B).mkQ (pencil_injective B)
      (pencilRelations B).ker_mkQ.symm (pencilRelations B).mkQ_surjective (Jet z m)).symm ≪≫
      pencilJetTor B z e E m).toLinearEquiv
  rw [jetNullity,(f.restrictScalars ℂ).finrank_eq,jetProfile_dimension]

include E in
theorem jet_block_count (m : ℕ) :
    (Finset.univ.filter fun i => e i = m+1).card =
      (jetNullity B z (m+1) - jetNullity B z m) -
      (jetNullity B z (m+2) - jetNullity B z (m+1)) := by
  simp only [jetNullity_profile B z e E,profile_recovers_blocks]

end
end Incidence.BilinearTensor
