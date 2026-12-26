module

public import CRT.Algebraic.Deformation.Lifting.BorderAction

/-!
# Ordered bases and reconstruction

At saturation use `border_iff_frame_limit` to test a chosen basis of the embedded algebra.
-/

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix Module ProductWitnessTangent ProjectiveProductPrograms Filter Topology
noncomputable section

variable {n k t d : ℕ}

/-- Ordered bases of conjugates of the full paired diagonal algebra. -/
def pairedFrames (t : ℕ) : Set (Fin t → Sq (t+t)) :=
  {v | Nonempty (PairedChart v t) ∧ LinearIndependent ℂ v}

/-- Independent decoded columns certify independent input matrices. -/
theorem decoder_independent (R : Sq n →ₗ[ℂ] (Fin d → ℂ)) (v : Fin d → Sq n)
    (h : IsUnit (columns R v).det) : LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have he : (columns R v) *ᵥ c = 0 := by
    funext j
    have hh := congrFun (congrArg R hc) j
    simpa [columns,mulVec,dotProduct,map_sum,Finset.sum_apply,mul_comm] using hh
  have hh := congrArg (fun x => (columns R v)⁻¹ *ᵥ x) he
  rw [mulVec_mulVec,nonsing_inv_mul _ h,one_mulVec,mulVec_zero] at hh
  rw [hh]; rfl

theorem pairedFrames_span {v : Fin t → Sq (t+t)} (hv : v ∈ pairedFrames t)
    (p : PairedChart v t) :
    Submodule.span ℂ (Set.range v) = LinearMap.range (model p.U p.V) := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨p.weights i,(p.eqn i).symm⟩
  · rw [finrank_span_eq_card hv.2,Fintype.card_fin]
    simpa using LinearMap.finrank_range_le (model p.U p.V)

theorem paired_basis_limit {X : Fin k → Sq (t+t)}
    (h : X ∈ closure {Y | Nonempty (PairedChart Y t)})
    (e : Basis (Fin t) ℂ (joint X)) :
    (fun i => (e i).val) ∈ closure (pairedFrames t) := by
  obtain ⟨R,_,hr⟩ := basis_decoder _ e
  obtain ⟨F,hc,he,hm,hu⟩ := frame_nearby R _ (fun j => (e j).property) hr
  rw [← he]
  apply mem_closure_iff_frequently.mpr
  apply hc.continuousAt.frequently
  apply ((mem_closure_iff_frequently.mp h).and_eventually hu).mono
  rintro Y ⟨⟨p⟩,hy⟩
  choose w hw using fun j => p.covers _ (hm Y j)
  exact ⟨⟨⟨p.U,p.V,p.uv,p.vu,w,fun j => (hw j).symm⟩⟩,decoder_independent _ _ hy⟩

def reconstruct (A : Sq (t+t)) (c : Fin k → Fin t → ℂ) (v : Fin t → Sq (t+t)) :
    Tensor (t+t) (t+t) k := fun i => A * ∑ j, c i j • v j

theorem reconstruct_exact (A : Sq (t+t)) (c : Fin k → Fin t → ℂ)
    {v : Fin t → Sq (t+t)} (h : v ∈ pairedFrames t) :
    reconstruct A c v ∈ Set.range (@tensorOfOutput (t+t) (t+t) t k) := by
  obtain ⟨p⟩ := h.1
  apply (paired_slices _).mpr
  refine ⟨A * p.U,p.V,fun i => ∑ j, c i j • p.weights j,fun i => ?_⟩
  have he : model p.U p.V (∑ j, c i j • p.weights j) = ∑ j, c i j • v j := by
    simp only [map_sum,map_smul,← p.eqn]
  change A * (∑ j, c i j • v j) = _
  rw [← he]
  unfold model
  simp only [LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_assoc]

theorem reconstruct_border (A : Sq (t+t)) (c : Fin k → Fin t → ℂ)
    {v : Fin t → Sq (t+t)} (h : v ∈ closure (pairedFrames t)) :
    reconstruct A c v ∈ closure (Set.range (@tensorOfOutput (t+t) (t+t) t k)) := by
  have hc : Continuous (reconstruct A c) := by
    apply continuous_pi
    intro i
    exact continuous_const.matrix_mul (continuous_finsetSum _ fun j _ =>
      (continuous_const (y := c i j)).smul (continuous_apply j))
  apply closure_mono _ (hc.continuousWithinAt.mem_closure_image h)
  rintro _ ⟨u,hu,rfl⟩
  exact reconstruct_exact A c hu

/-- The closure concerns embedded algebra bases, including their action
on inputs. Abstract algebra laws alone are not the tested data. -/
theorem border_iff_frame_limit (T : Tensor (t+t) (t+t) k) (b : Fin k → ℂ)
    (hb : IsUnit (mixedContraction T b).det)
    (e : Basis (Fin t) ℂ (joint (chart b T))) :
    T ∈ closure (Set.range (@tensorOfOutput (t+t) (t+t) t k)) ↔
      (fun i => (e i).val) ∈ closure (pairedFrames t) := by
  refine ⟨fun h => paired_basis_limit (border_chart T b hb h) e,fun h => ?_⟩
  let X := chart b T
  let y (i) : joint X := ⟨X i,Algebra.subset_adjoin ⟨i,rfl⟩⟩
  let c (i) (j) := e.repr (y i) j
  have he : reconstruct (mixedContraction T b) c (fun i => (e i).val) = T := by
    funext i
    have hs := congrArg (joint X).val (e.sum_repr (y i))
    rw [map_sum] at hs
    simp only [map_smul] at hs
    change ∑ j, c i j • (e j).val = X i at hs
    change mixedContraction T b * (∑ j, c i j • (e j).val) = slice T i
    rw [hs]
    unfold X chart
    rw [← Matrix.mul_assoc,mul_nonsing_inv _ hb,Matrix.one_mul]
  exact he ▸ reconstruct_border (mixedContraction T b) c h

end
end Incidence.BilinearTensor
