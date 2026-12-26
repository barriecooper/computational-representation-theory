module

public import CRT.Algebraic.Deformation.Lifting.SharedFactors

/-!
# Rank constraints on collisions of two matrix directions
-/

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix ProductWitnessTangent ProjectiveProductPrograms
noncomputable section

variable {n : ℕ}

/-- Square complex matrices in the fixed input coordinates. -/
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

theorem plane_collision_rank (P Q N : Sq n) (hp : P.rank ≤ 2) (hq : Q.rank ≤ 2)
    (hl : P * N = N) (hr : N * Q = N) (a : ℂ) :
    (P + a • N).rank ≤ 2 ∧ (Q - a • N).rank ≤ 2 := by
  have he : P + a • N = P * (1 + a • N) := by rw [mul_add,mul_one,Matrix.mul_smul,hl]
  have hf : Q - a • N = (1 - a • N) * Q := by rw [sub_mul,one_mul,Matrix.smul_mul,hr]
  rw [he,hf]
  exact ⟨(rank_mul_le_left _ _).trans hp,(rank_mul_le_right _ _).trans hq⟩

def planePair (A B : Sq n) : Tensor n n 2 := ![A,B]

theorem plane_collision (P Q N : Sq n) (hp : P.rank ≤ 2) (hq : Q.rank ≤ 2)
    (hl : P * N = N) (hr : N * Q = N) (r : ℂ) :
    planePair (P+Q) (r • (P+Q) + N) ∈ closure (Set.range (@tensorOfOutput n n 2 2)) := by
  let f (z : ℂ) := planePair (P+Q) (r • (P+Q) + N + z • P)
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [f,planePair] <;> fun_prop
  have hz : f 0 = planePair (P+Q) (r • (P+Q) + N) := by simp [f]
  rw [← hz]
  apply closure_mono _ (hc.continuousWithinAt.mem_closure_image
    (show (0 : ℂ) ∈ closure ({0}ᶜ : Set ℂ) from dense_compl_singleton 0 0))
  rintro _ ⟨z,hz,rfl⟩
  have hn : z ≠ 0 := hz
  obtain ⟨h₁,h₂⟩ := plane_collision_rank P Q N hp hq hl hr z⁻¹
  apply (actual_mixed_iff_rank_two _).mpr
  refine ⟨![![1,1],![r+z,r]],![P+z⁻¹ • N,Q-z⁻¹ • N],?_,?_⟩
  · intro i
    fin_cases i
    · exact h₁
    · exact h₂
  · intro i x y
    fin_cases i <;> simp [f,planePair,Fin.sum_univ_two]; field_simp; ring

theorem plane_exact_three (P Q N : Sq n) (hp : P.rank ≤ 2) (hq : Q.rank ≤ 2)
    (hl : P * N = N) (r : ℂ) :
    planePair (P+Q) (r • (P+Q) + N) ∈ Set.range (@tensorOfOutput n n 3 2) := by
  have hn : N.rank ≤ 2 := hl ▸ (rank_mul_le_left P N).trans hp
  apply (actual_mixed_iff_rank_two _).mpr
  refine ⟨![![1,1,0],![r,r,1]],![P,Q,N],?_,?_⟩
  · intro i
    fin_cases i
    · exact hp
    · exact hq
    · exact hn
  · intro i x y
    fin_cases i <;> simp [planePair,Fin.sum_univ_succ]; ring

open Module Submodule

theorem intermediate_plane {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (U V : Submodule ℂ E) (h : U ≤ V) (d : ℕ)
    (hd : finrank ℂ U ≤ d) (hv : d ≤ finrank ℂ V) :
    ∃ W : Submodule ℂ E, U ≤ W ∧ W ≤ V ∧ finrank ℂ W = d := by
  induction d,hd using Nat.le_induction with
  | base => exact ⟨U,le_rfl,h,rfl⟩
  | succ n _ ih =>
    obtain ⟨W,hu,hw,hd⟩ := ih (by omega)
    have hn : ¬ V ≤ W := fun e => by have := finrank_mono e; omega
    obtain ⟨x,hx,hnx⟩ := Set.not_subset.mp hn
    exact ⟨W ⊔ ℂ ∙ x,hu.trans le_sup_left,sup_le hw (span_le.mpr (Set.singleton_subset_iff.mpr hx)),
      (finrank_sup_span_singleton hnx).trans (by rw [hd])⟩

theorem square_zero_planes (N : Sq 4) (hz : N * N = 0) :
    ∃ P Q : Sq 4, P + Q = 1 ∧ P.rank ≤ 2 ∧ Q.rank ≤ 2 ∧ P * N = N ∧ N * Q = N := by
  let f := toLin' N
  have h : LinearMap.range f ≤ LinearMap.ker f := by
    rintro _ ⟨v,rfl⟩
    change (toLin' N ∘ₗ toLin' N) v = 0
    rw [← toLin'_mul,hz,map_zero,LinearMap.zero_apply]
  have he := f.finrank_range_add_finrank_ker
  have hd := finrank_mono h
  simp only [finrank_pi,Fintype.card_fin] at he
  obtain ⟨W,hu,hw,hW⟩ := intermediate_plane _ _ h 2 (by omega) (by omega)
  obtain ⟨V,hv⟩ := W.exists_isCompl
  have hV := finrank_add_eq_of_isCompl hv
  simp only [finrank_pi,Fintype.card_fin] at hV
  let P := toLin'.symm (W.projection V hv)
  let Q := toLin'.symm (V.projection W hv.symm)
  have hp : P + Q = 1 := by
    apply toLin'.injective
    rw [map_add,toLin'_one]
    simpa only [P,Q,LinearEquiv.apply_symm_apply] using projection_add_projection_eq_id hv
  refine ⟨P,Q,hp,?_,?_,?_,?_⟩
  · change finrank ℂ (LinearMap.range (toLin' P)) ≤ 2
    rw [show toLin' P = _ from toLin'.apply_symm_apply _,range_projection,hW]
  · change finrank ℂ (LinearMap.range (toLin' Q)) ≤ 2
    rw [show toLin' Q = _ from toLin'.apply_symm_apply _,range_projection]
    omega
  · apply toLin'.injective
    rw [toLin'_mul,show toLin' P = _ from toLin'.apply_symm_apply _]
    exact LinearMap.ext fun x => projection_apply_left hv ⟨f x,hu ⟨x,rfl⟩⟩
  · have hnp : N * P = 0 := by
      apply toLin'.injective
      rw [toLin'_mul,map_zero,show toLin' P = _ from toLin'.apply_symm_apply _]
      apply LinearMap.ext
      intro x
      apply LinearMap.mem_ker.mp
      apply hw
      exact (range_projection hv).le ⟨x,rfl⟩
    have heq := congrArg (fun A => N * A) hp
    rwa [mul_add,hnp,zero_add,mul_one] at heq

theorem square_zero_border (N : Sq 4) (hz : N * N = 0) (r : ℂ) :
    planePair 1 (r • (1 : Sq 4) + N) ∈ closure (Set.range (@tensorOfOutput 4 4 2 2)) ∧
    planePair 1 (r • (1 : Sq 4) + N) ∈ Set.range (@tensorOfOutput 4 4 3 2) := by
  obtain ⟨P,Q,he,hp,hq,hl,hr⟩ := square_zero_planes N hz
  rw [← he]
  exact ⟨plane_collision P Q N hp hq hl hr r,plane_exact_three P Q N hp hq hl r⟩

end
end Incidence.BilinearTensor
