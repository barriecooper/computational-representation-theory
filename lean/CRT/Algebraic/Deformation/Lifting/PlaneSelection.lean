module

public import CRT.Algebraic.Deformation.Lifting.FourPencil

@[expose] public section

namespace Incidence.BilinearTensor

open Polynomial Matrix Module Submodule
noncomputable section

variable {n : ℕ}

/-- Restrict rank-nullity to the image of G. -/
private theorem rank_step (F G H : Sq n) (hz : F * (H * G) = 0) (hc : H * G = G * H) :
    (F * G).rank + (H * G).rank ≤ G.rank := by
  let W := LinearMap.range (toLin' G)
  let f := (toLin' F).domRestrict W
  have he := f.finrank_range_add_finrank_ker
  have hr : LinearMap.range f = LinearMap.range (toLin' (F * G)) := by
    rw [toLin'_mul,LinearMap.range_comp,← LinearMap.range_domRestrict]
  have hi : LinearMap.range (toLin' (H * G)) ≤ (LinearMap.ker f).map W.subtype := by
    rintro _ ⟨x,rfl⟩
    have hw : toLin' (H*G) x ∈ W := by
      rw [hc,toLin'_mul]
      exact ⟨_,rfl⟩
    refine ⟨⟨_,hw⟩,?_,rfl⟩
    change (toLin' F ∘ₗ toLin' (H*G)) x = 0
    rw [← toLin'_mul,hz,map_zero,LinearMap.zero_apply]
  rw [hr] at he
  exact (Nat.add_le_add_left ((finrank_mono hi).trans (finrank_map_le _ _)) _).trans_eq he

/-- Select a linear factor whose complementary product has rank at most two.
If a trial factor fails, its kernel on the current image has dimension at
least three, so deleting it leaves enough room for the induction. -/
theorem select_factor (B : Sq n) (t : ℕ) (p g : ℂ[X]) (hm : p.Monic)
    (hd : p.natDegree = t+1) (hz : aeval B (p*g) = 0)
    (hr : (aeval B g).rank ≤ 2*(t+1)) :
    ∃ a q, p = (X-C a)*q ∧ q.Monic ∧ q.natDegree = t ∧ (aeval B (q*g)).rank ≤ 2 := by
  induction t using Nat.strong_induction_on generalizing p g with
  | ind t ih =>
    obtain ⟨a,ha⟩ := Complex.exists_root (f := p) (by rw [degree_eq_natDegree hm.ne_zero,hd]; exact_mod_cast Nat.succ_pos t)
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr ha
    rw [hq] at hm hd hz
    have hqm := (monic_X_sub_C a).of_mul_monic_left hm
    rw [natDegree_mul (monic_X_sub_C a).ne_zero hqm.ne_zero,natDegree_X_sub_C] at hd
    by_cases h : (aeval B (q*g)).rank ≤ 2
    · exact ⟨a,q,hq,hqm,by omega,h⟩
    rw [mul_assoc,map_mul,map_mul] at hz
    have hs := rank_step _ _ _ hz (by rw [← map_mul,← map_mul,mul_comm q])
    rw [map_mul] at h
    obtain _ | t := t
    · omega
    have hsmall : (aeval B ((X-C a)*g)).rank ≤ 2*(t+1) := by rw [map_mul]; omega
    obtain ⟨b,r,he,hm',hd',hr'⟩ := ih t (by omega) q ((X-C a)*g) hqm (by omega) (by
      rw [mul_left_comm,map_mul,map_mul]; exact hz) hsmall
    refine ⟨b,(X-C a)*r,by rw [hq,he,mul_left_comm],(monic_X_sub_C a).mul hm',?_,?_⟩
    · rw [natDegree_mul (monic_X_sub_C a).ne_zero hm'.ne_zero,natDegree_X_sub_C,hd',add_comm]
    · rwa [mul_assoc,mul_left_comm]

theorem eigenplane {t : ℕ} (B : Sq (t+t+2)) (p : ℂ[X]) (hm : p.Monic)
    (hd : p.natDegree = t+1) (hs : B.charpoly = p^2) (hz : aeval B p = 0) :
    ∃ (a : ℂ) (q : ℂ[X]) (W : Submodule ℂ (Fin (t+t+2) → ℂ)),
      p = (X-C a)*q ∧ q.Monic ∧ q.natDegree = t ∧ finrank ℂ W = 2 ∧
      LinearMap.range (toLin' (aeval B q)) ≤ W ∧
      W ≤ LinearMap.ker (toLin' (a • (1 : Sq (t+t+2)) - B)) := by
  obtain ⟨a,q,hq,hqm,hqd,hr⟩ := select_factor B t p 1 hm hd (by simpa using hz)
    (by rw [map_one,rank_one,Fintype.card_fin]; omega)
  rw [mul_one] at hr
  let A := a • (1 : Sq (t+t+2)) - B
  have hA := root_rank B p hs hz a (by simp [hq])
  have hle : LinearMap.range (toLin' (aeval B q)) ≤ LinearMap.ker (toLin' A) := by
    rintro _ ⟨x,rfl⟩
    change (toLin' A ∘ₗ toLin' (aeval B q)) x = 0
    rw [hq,map_mul,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one] at hz
    rw [← toLin'_mul,show A = -(B - a • (1 : Sq (t+t+2))) by unfold A; abel,
      neg_mul,hz,neg_zero,map_zero,LinearMap.zero_apply]
  have hdim := (toLin' A).finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at hdim
  change finrank ℂ (LinearMap.range (toLin' A)) ≤ t+t at hA
  obtain ⟨W,hu,hw,hW⟩ := intermediate_plane _ _ hle 2 hr (by omega)
  exact ⟨a,q,W,hq,hqm,hqd,hW,hu,hw⟩

end
end Incidence.BilinearTensor
