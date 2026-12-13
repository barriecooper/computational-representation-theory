module

public import CRT.Algebraic.Deformation.Lifting.BorderPencil
public import CRT.Algebraic.Deformation.Lifting.ExactPencil
public import CRT.Algebraic.Deformation.Lifting.PlaneCollision

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix Polynomial ProductWitnessTangent ProjectiveProductPrograms
noncomputable section

theorem omit_index {n : ℕ} (f : Fin n → Fin (n+1)) :
    ∃ (i : Fin (n+1)) (g : Fin n → Fin n), f = i.succAbove ∘ g := by
  have hn : ¬ Function.Surjective f := by
    intro h
    have := Fintype.card_le_of_surjective f h
    simp at this
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  have h (x) : f x ∈ Set.range i.succAbove := by
    rw [Fin.range_succAbove]
    exact hi x
  choose g hg using h
  exact ⟨i,g,funext fun x => (hg x).symm⟩

theorem cofactor_rank {n : ℕ} (A : Sq (n+2)) (h : A.adjugate = 0) : A.rank ≤ n := by
  apply (rank_le_iff_minors_zero _ _).mpr
  intro r c
  obtain ⟨i,u,rfl⟩ := omit_index r
  obtain ⟨j,v,rfl⟩ := omit_index c
  rw [← Matrix.submatrix_submatrix]
  have he := adjugate_fin_succ_eq_det_submatrix A j i
  rw [h,Matrix.zero_apply] at he
  have hz := (mul_eq_zero.mp he.symm).resolve_left (by simp)
  by_contra hn
  have hr := rank_submatrix_le (A.submatrix i.succAbove j.succAbove) u v
  rw [rank_of_det_ne_zero hn,Fintype.card_fin] at hr
  have hu : IsUnit (A.submatrix i.succAbove j.succAbove) := Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    (le_antisymm (rank_le_card_height _) (by simpa using hr)))
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hz

theorem root_rank {n : ℕ} (B : Sq (n+2)) (h : ℂ[X]) (hs : B.charpoly = h^2)
    (ha : aeval B h = 0) (a : ℂ) (hz : eval a h = 0) :
    (a • (1 : Sq (n+2)) - B).rank ≤ n := by
  apply cofactor_rank
  have he : a • (1 : Sq (n+2)) - B = (evalRingHom a).mapMatrix B.charmatrix := by
    ext i j
    change _ = eval a (B.charmatrix i j)
    simp [charmatrix_apply,diagonal_apply,Matrix.one_apply,apply_ite (eval a)]
  rw [he,← RingHom.map_adjugate]
  ext i j
  obtain ⟨g,hg⟩ := (adjugate_criterion B h hs).mp ha i j
  change eval a (B.charmatrix.adjugate i j) = 0
  rw [hg,eval_mul,hz,zero_mul]

private theorem two_roots (h : ℂ[X]) (hm : h.Monic) (hd : h.natDegree = 2) :
    ∃ a b : ℂ, h = (X - C a) * (X - C b) := by
  obtain ⟨a,ha⟩ := Complex.exists_root (f := h) (by rw [degree_eq_natDegree hm.ne_zero,hd]; decide)
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr ha
  rw [hq] at hm hd
  have hqm := (monic_X_sub_C a).of_mul_monic_left hm
  rw [natDegree_mul (monic_X_sub_C a).ne_zero hqm.ne_zero,natDegree_X_sub_C] at hd
  exact ⟨a,-q.coeff 0,by rw [hq,map_neg,sub_neg_eq_add,← hqm.eq_X_add_C (by omega)]⟩

theorem four_border_iff (B : Sq 4) :
    planePair 1 B ∈ closure (Set.range (@tensorOfOutput 4 4 2 2)) ↔
      ∃ h : ℂ[X], h.Monic ∧ h.natDegree = 2 ∧ B.charpoly = h^2 ∧ aeval B h = 0 := by
  have hi : mixedContraction (planePair 1 B) ![1,0] = 1 := by
    ext; simp [mixedContraction,planePair,Fin.sum_univ_two]
  have hb : mixedContraction (planePair 1 B) ![0,1] = B := by
    ext; simp [mixedContraction,planePair,Fin.sum_univ_two]
  constructor
  · intro ht
    have he := border_regular_pencil _ ht ![1,0] ![0,1] (by rw [hi,det_one]; exact isUnit_one)
    simpa only [hi,hb,inv_one,one_mul] using he
  · rintro ⟨h,hm,hd,hs,ha⟩
    obtain ⟨a,b,he⟩ := two_roots h hm hd
    by_cases hab : a = b
    · subst b
      rw [he,map_mul,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one] at ha
      simpa using (square_zero_border _ ha a).1
    · have hr := root_rank B h hs ha
      have hp := hr a (by simp [he])
      have hq := hr b (by simp [he])
      apply subset_closure
      apply (actual_mixed_iff_rank_two _).mpr
      let P := a • (1 : Sq 4) - B
      let Q := b • (1 : Sq 4) - B
      refine ⟨![![(a-b)⁻¹,-(a-b)⁻¹],![b/(a-b),-a/(a-b)]],![P,Q],?_,?_⟩
      · intro i
        fin_cases i
        · exact hp
        · exact hq
      · intro i x y
        have hn := sub_ne_zero.mpr hab
        fin_cases i <;> simp [planePair,Fin.sum_univ_two,P,Q] <;> field_simp <;> ring

/-- Every nonzero square-zero second slice gives a strict gap at size four. -/
theorem square_zero_gap (N : Sq 4) (hz : N * N = 0) (hn : N ≠ 0) :
    planePair 1 N ∈ Set.range (@tensorOfOutput 4 4 3 2) ∧
    (∀ t, planePair 1 N ∈ Set.range (@tensorOfOutput 4 4 t 2) → 3 ≤ t) ∧
    planePair 1 N ∈ closure (Set.range (@tensorOfOutput 4 4 2 2)) ∧
    ∀ t, planePair 1 N ∈ closure (Set.range (@tensorOfOutput 4 4 t 2)) → 2 ≤ t := by
  have hi : mixedContraction (planePair 1 N) ![1,0] = 1 := by
    ext; simp [mixedContraction,planePair,Fin.sum_univ_two]
  have hb : IsUnit (mixedContraction (planePair 1 N) ![1,0]).det := by
    rw [hi,det_one]; exact isUnit_one
  have lower := fun t => regular_budget_lower (t := 2) (n := t) _ _ hb
  have he := square_zero_border N hz 0
  rw [zero_smul,zero_add] at he
  refine ⟨he.2,?_,he.1,lower⟩
  intro t ht
  have hl := lower t (subset_closure ht)
  by_contra! hlt
  obtain rfl : t = 2 := by omega
  obtain ⟨U,V,z,hu,hv,h⟩ := (exact_regular_iff _ _ hb).mp ht
  have hh := h 1
  rw [hi,inv_one,one_mul] at hh
  change N = U * diagonal (repeated (z 1)) * V at hh
  let D := diagonal (repeated (z 1))
  have hd : V * N * U = D := by
    rw [hh,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,one_mul,Matrix.mul_assoc,hv,mul_one]
  have hdd : D * D = 0 := by
    rw [← hd]
    calc
      _ = V * N * (U * V) * N * U := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hu,Matrix.mul_one,Matrix.mul_assoc V N,hz,Matrix.mul_zero,Matrix.zero_mul]
  have hz' : repeated (z 1) = 0 := by
    funext i
    have hi' := congrArg (fun M : Matrix (Double 2) (Double 2) ℂ => M i i) hdd
    simpa [D,diagonal_mul_diagonal] using hi'
  exact hn (by rw [hh,hz']; simp)

end
end Incidence.BilinearTensor
