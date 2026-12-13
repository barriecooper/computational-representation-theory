module

public import CRT.Algebraic.Deformation.Lifting.PlaneCollision

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix ProductWitnessTangent ProjectiveProductPrograms
noncomputable section

/-- Reweight a separated witness to test three arbitrary directions. -/
theorem joint_border_identity {t k : ℕ} (T : Tensor (t+t) (t+t) k)
    (ht : T ∈ closure (Set.range (@tensorOfOutput (t+t) (t+t) t k)))
    (a b d : Fin k → ℂ) :
    mixedContraction T b * (mixedContraction T a).adjugate * mixedContraction T d =
      mixedContraction T d * (mixedContraction T a).adjugate * mixedContraction T b := by
  let w : Fin 3 → Fin k → ℂ := ![a,b,d]
  let F (U : Tensor (t+t) (t+t) k) : Tensor (t+t) (t+t) 3 := fun i => mixedContraction U (w i)
  have hc : Continuous F := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro x
    apply continuous_pi
    intro y
    exact (continuous_mixedContraction.comp
      (continuous_id.prodMk (continuous_const (y := w i)))).matrix_elem x y
  have hf : F T ∈ closure (costImage (t+t) (t+t) 3 (t+t)) := by
    apply closure_mono _ (image_closure_subset_closure_image hc (Set.mem_image_of_mem F ht))
    rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
    obtain ⟨D,hD⟩ := actual_mixedCoefficient_separated p
    rw [← hD]
    refine ⟨⟨D.left,D.right,fun i j => ∑ l, w i l * D.weight l j⟩,?_⟩
    funext i x y
    simp only [F,Decomposition.tensor,mixedContraction,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm
  exact border_slice_adjugate_commute hf 0 1 2

def chainSlices : Tensor 6 6 3 :=
  ![(1 : Matrix (Fin 6) (Fin 6) ℂ),single 0 1 1,single 1 2 1]

theorem chain_not_border_three :
    chainSlices ∉ closure (Set.range (@tensorOfOutput 6 6 3 3)) := by
  intro h
  have he := border_slice_adjugate_commute
    (closure_mono (by rintro _ ⟨p,rfl⟩; exact actual_mixedCoefficient_separated p) h) 0 1 2
  change (single 0 1 1 : Matrix (Fin 6) (Fin 6) ℂ) * (1 : Matrix (Fin 6) (Fin 6) ℂ).adjugate *
    single 1 2 1 = single 1 2 1 * (1 : Matrix (Fin 6) (Fin 6) ℂ).adjugate * single 0 1 1 at he
  simp only [adjugate_one,mul_one,single_mul_single_same] at he
  have hz := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 0 2) he
  norm_num [single,Matrix.mul_apply] at hz

theorem chain_invertible (x y : ℂ) :
    (mixedContraction chainSlices ![1,x,y]).det = 1 := by
  rw [det_of_isUpperTriangular]
  · apply Finset.prod_eq_one
    intro i _
    fin_cases i <;> simp [mixedContraction,chainSlices,Fin.sum_univ_succ,single]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [mixedContraction,chainSlices,Fin.sum_univ_succ,single]

private theorem two_pivots {t : ℕ} (c : Fin 3 → Fin t → ℂ)
    (f g : Fin t → ℂ) (hf : ∑ i, c 1 i * f i = 1) (hg : ∑ i, c 2 i * g i = 1)
    (hz : ∑ i, c 2 i * f i = 0) :
    ∃ i j, c 1 i * c 2 j - c 2 i * c 1 j ≠ 0 := by
  by_contra! h
  have he : (∑ i, c 1 i * f i) * (∑ j, c 2 j * g j) =
      (∑ i, c 2 i * f i) * (∑ j, c 1 j * g j) := by
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    linear_combination f i * g j * h i j
  simp [hf,hg,hz] at he

/-- Eliminate two weight columns while keeping an invertible contraction. -/
theorem two_pivot_lower {n t : ℕ} (T : Tensor n n 3) (x₁ y₁ x₂ y₂ : Fin n)
    (h₁ : T 1 x₁ y₁ = 1) (h₂ : T 2 x₂ y₂ = 1) (h₀ : T 2 x₁ y₁ = 0)
    (hiu : ∀ x y, IsUnit (mixedContraction T ![1,x,y]).det)
    (ht : T ∈ Set.range (@tensorOfOutput n n t 3)) : n ≤ 2 * (t-1-1) := by
  obtain ⟨c,u,v,h⟩ := (actual_mixed_iff_paired _).mp ht
  let M (j : Fin t) (x y : Fin n) := u j (Fin.castAdd n x) * v j (Fin.natAdd n y) +
    v j (Fin.castAdd n x) * u j (Fin.natAdd n y)
  obtain ⟨i,j,hij⟩ := two_pivots c (fun a => M a x₁ y₁) (fun a => M a x₂ y₂)
    ((h 1 x₁ y₁).symm.trans h₁) ((h 2 x₂ y₂).symm.trans h₂) ((h 2 x₁ y₁).symm.trans h₀)
  have hne : i ≠ j := by rintro rfl; exact hij (by ring)
  let D := c 1 i * c 2 j - c 2 i * c 1 j
  have hn : D ≠ 0 := hij
  let x := (c 2 i * c 0 j - c 0 i * c 2 j) / D
  let y := (c 0 i * c 1 j - c 1 i * c 0 j) / D
  let b : Fin 3 → ℂ := ![1,x,y]
  let w (s : Fin t) := ∑ l, b l * c l s
  have hi : w i = 0 := by
    simp [w,b,Fin.sum_univ_succ,x,y]
    field_simp
    unfold D
    ring
  have hj : w j = 0 := by
    simp [w,b,Fin.sum_univ_succ,x,y]
    field_simp
    unfold D
    ring
  let S := (Finset.univ.erase i).erase j
  have he : mixedContraction T b =
      (show Matrix (Fin n) (Fin n) ℂ from fun p q => ∑ a : S, w a * M a p q) := by
    ext p q
    change ∑ l, b l * T l p q = _
    rw [Finset.sum_coe_sort S (fun a => w a * M a p q)]
    have hs : ∑ a, w a * M a p q = ∑ a ∈ S, w a * M a p q := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),hi,zero_mul,zero_add,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ j⟩),
        hj,zero_mul,zero_add]
    rw [← hs]
    simp only [h,w,M,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    exact Finset.sum_comm
  have hr : (mixedContraction T b).rank ≤ 2 * Fintype.card S := by
    rw [he]
    exact rank_weighted_pairs (fun a : S => fun p => u a (Fin.castAdd n p))
      (fun a => fun p => v a (Fin.castAdd n p)) (fun a => fun q => v a (Fin.natAdd n q))
      (fun a => fun q => u a (Fin.natAdd n q)) (fun a => w a)
  rw [rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr
    (hiu x y)),
    Fintype.card_fin,Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_erase.mpr
      ⟨hne.symm,Finset.mem_univ j⟩),Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin] at hr
  exact hr

theorem chain_exact_lower {t : ℕ}
    (ht : chainSlices ∈ Set.range (@tensorOfOutput 6 6 t 3)) : 5 ≤ t := by
  have h := two_pivot_lower chainSlices 0 1 1 2 (by simp [chainSlices,single])
    (by simp [chainSlices,single]) (by simp [chainSlices,single])
    (fun x y => by rw [chain_invertible]; exact isUnit_one) ht
  omega

private def duo (i j : Fin 6) : Sq 6 := single i i 1 + single j j 1

private theorem two_entries (i j a b : Fin 6) :
    (single i j 1 + single a b 1 : Sq 6).rank ≤ 2 := by
  let L : Matrix (Fin 6) (Fin 2) ℂ := fun x => ![if i = x then 1 else 0,if a = x then 1 else 0]
  let R : Matrix (Fin 2) (Fin 6) ℂ := ![fun y => if j = y then 1 else 0,fun y => if b = y then 1 else 0]
  have he : (single i j 1 + single a b 1 : Sq 6) = L * R := by
    ext x y
    rw [Matrix.mul_apply]
    simp [L,R,single,Fin.sum_univ_two,mul_ite,ite_and]
    split_ifs <;> simp_all
  rw [he]
  exact (rank_mul_le_left _ _).trans (rank_le_width _)

private theorem one_entry (i j : Fin 6) : (single i j 1 : Sq 6).rank ≤ 2 := by
  let L : Matrix (Fin 6) (Fin 1) ℂ := fun x _ => if i = x then 1 else 0
  let R : Matrix (Fin 1) (Fin 6) ℂ := fun _ y => if j = y then 1 else 0
  have he : (single i j 1 : Sq 6) = L * R := by
    ext x y
    rw [Matrix.mul_apply]
    simp [L,R,single,mul_ite,ite_and]
    split_ifs <;> simp_all
  rw [he]
  exact (rank_mul_le_left _ _).trans ((rank_le_width _).trans (by decide))

private theorem partition_six : duo 0 3 + duo 1 4 + duo 2 5 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [duo,single,one_apply]

theorem chain_exact_five : chainSlices ∈ Set.range (@tensorOfOutput 6 6 5 3) := by
  apply (actual_mixed_iff_rank_two _).mpr
  refine ⟨![![1,1,1,0,0],![0,0,0,1,0],![0,0,0,0,1]],
    ![duo 0 3,duo 1 4,duo 2 5,single 0 1 1,single 1 2 1],?_,?_⟩
  · intro j
    fin_cases j
    · exact two_entries 0 0 3 3
    · exact two_entries 1 1 4 4
    · exact two_entries 2 2 5 5
    · exact one_entry 0 1
    · exact one_entry 1 2
  · intro i x y
    have he := congrArg (fun A : Sq 6 => A x y) partition_six
    fin_cases i <;> simp [chainSlices,Fin.sum_univ_succ];
      simpa [add_assoc] using he.symm

theorem chain_border_four : chainSlices ∈ closure (Set.range (@tensorOfOutput 6 6 4 3)) := by
  let P := duo 0 3
  let Q := duo 1 4
  let N : Sq 6 := single 0 1 1
  let V : Sq 6 := single 1 2 1
  let f (z : ℂ) : Tensor 6 6 3 := ![(1 : Sq 6),N + z • P,V]
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [f] <;> fun_prop
  have hz : f 0 = chainSlices := by simp [f,N,V,chainSlices]
  rw [← hz]
  apply closure_mono _ (hc.continuousWithinAt.mem_closure_image
    (show (0 : ℂ) ∈ closure ({0}ᶜ : Set ℂ) from dense_compl_singleton 0 0))
  rintro _ ⟨z,hz,rfl⟩
  have hn : z ≠ 0 := hz
  have hl : P * N = N := by
    ext i j
    simp [P,N,duo,single,Matrix.mul_apply,Fin.sum_univ_succ]
    split_ifs <;> simp_all
  have hr : N * Q = N := by
    ext i j
    simp [Q,N,duo,single,Matrix.mul_apply,Fin.sum_univ_succ]
    split_ifs <;> simp_all
  obtain ⟨h₁,h₂⟩ := plane_collision_rank P Q N (two_entries 0 0 3 3) (two_entries 1 1 4 4) hl hr z⁻¹
  apply (actual_mixed_iff_rank_two _).mpr
  refine ⟨![![1,1,1,0],![z,0,0,0],![0,0,0,1]],
    ![P+z⁻¹ • N,Q-z⁻¹ • N,duo 2 5,V],?_,?_⟩
  · intro j
    fin_cases j
    · exact h₁
    · exact h₂
    · exact two_entries 2 2 5 5
    · exact one_entry 1 2
  · intro i x y
    have he : P x y + Q x y + duo 2 5 x y = (1 : Sq 6) x y :=
      congrArg (fun A : Sq 6 => A x y) partition_six
    fin_cases i <;> simp [f,Fin.sum_univ_succ]
    · rw [← he]
      ring
    · field_simp
      ring

end
end Incidence.BilinearTensor
