module

public import CRT.Algebraic.Deformation.Lifting.TruncatedMultiplication

@[expose] public section

namespace Incidence.BilinearTensor

open Polynomial ProductWitnessTangent ProjectiveProductPrograms
noncomputable section

/-- Length n+1. Each charged product supplies two evaluations with a
common output weight, one at a and the other at 1-a. -/
def pairCount (n : ℕ) := n + (n+2)/2

def node (i : Fin t) : ℂ := i.val + 2

def samples (n : ℕ) : degreeLE ℂ (↑(2*n : ℕ)) →ₗ[ℂ] (Fin (pairCount n) → ℂ) where
  toFun p i := p.val.eval (node i) * (1-node i)^(n+1) -
    p.val.eval (1-node i) * (node i)^(n+1)
  map_add' x y := by ext; simp; ring
  map_smul' c x := by ext; simp; ring

private def nodes (t : ℕ) : Option (Fin t ⊕ Fin t) → ℂ
  | none => 1/2
  | some (.inl i) => node i
  | some (.inr i) => 1-node i

private theorem nodes_injective (t : ℕ) : Function.Injective (nodes t) := by
  have hn (i : Fin t) : 2 ≤ (node i).re := by simp [node]
  have hl (i : Fin t) : (1-node i).re ≤ -1 := by
    rw [Complex.sub_re,Complex.one_re]; linarith [hn i]
  have hpos (i : Fin t) : node i ≠ 1/2 := by
    intro h
    have := hn i
    rw [h] at this
    norm_num at this
  have hneg (i : Fin t) : 1-node i ≠ 1/2 := by
    intro h
    have := hl i
    rw [h] at this
    norm_num at this
  have hdis (i j : Fin t) : node i ≠ 1-node j := by
    intro h
    have := hn i
    rw [h] at this
    linarith [hl j]
  rintro (_|i|i) (_|j|j) h <;> simp only [nodes] at h
  · rfl
  · exact (hpos j h.symm).elim
  · exact (hneg j h.symm).elim
  · exact (hpos i h).elim
  · simpa [node,Fin.ext_iff] using h
  · exact (hdis i j h).elim
  · exact (hneg i h).elim
  · exact (hdis j i h.symm).elim
  · simpa [node,Fin.ext_iff] using h

/-- The antisymmetric polynomial has two roots per sample and a free
root at the fixed point. Coprimality recovers the low coefficients. -/
theorem samples_kernel (n : ℕ) (p : degreeLE ℂ (↑(2*n : ℕ))) (hp : samples n p = 0) :
    X^(n+1) ∣ p.val := by
  let D := p.val * (1-X)^(n+1) - p.val.comp (1-X)*X^(n+1)
  have he (a : ℂ) : D.eval a = p.val.eval a*(1-a)^(n+1) - p.val.eval (1-a)*a^(n+1) := by
    simp [D,eval_comp]
  have hz (i : Fin (pairCount n)) : D.eval (node i) = 0 := (he _).trans (congrFun hp i)
  have hzero : D = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero D (nodes_injective (pairCount n))
    · rintro (_|i|i)
      · rw [nodes,he,show (1:ℂ)-1/2 = 1/2 by norm_num,sub_self]
      · exact hz i
      · rw [nodes,he,sub_sub_cancel]
        exact sub_eq_zero.mpr (sub_eq_zero.mp ((he _).symm.trans (hz i))).symm
    · have hd : p.val.natDegree ≤ 2*n := natDegree_le_of_degree_le (mem_degreeLE.mp p.property)
      have hx : (1-X : ℂ[X]).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (by simp)
      have hpow : ((1-X : ℂ[X])^(n+1)).natDegree ≤ n+1 :=
        natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (n+1) hx)
      have hc : (p.val.comp (1-X)).natDegree ≤ 2*n := by
        rw [natDegree_comp]
        exact (Nat.mul_le_mul hd hx).trans (by simp)
      have hD : D.natDegree ≤ 2*n+(n+1) :=
        (natDegree_sub_le _ _).trans (max_le
          (natDegree_mul_le.trans (Nat.add_le_add hd hpow))
          (natDegree_mul_le.trans (Nat.add_le_add hc (natDegree_X_pow _).le)))
      rw [Fintype.card_option,Fintype.card_sum,Fintype.card_fin]
      unfold pairCount
      omega
  have hcop : IsCoprime (X : ℂ[X]) (1-X) := ⟨1,1,by ring⟩
  apply (hcop.pow (m := n+1) (n := n+1)).dvd_of_dvd_mul_right
  rw [sub_eq_zero.mp hzero]
  exact dvd_mul_left _ _

/-- Recover the requested coefficient by a linear readout on the
sample image, then extend the readout to all register tuples. -/
theorem reflected_readout (n : ℕ) (i : Fin (n+1)) :
    ∃ c : Fin (pairCount n) → ℂ, ∀ p : degreeLE ℂ (↑(2*n : ℕ)),
      p.val.coeff i.val = ∑ j, c j * samples n p j := by
  let g := (lcoeff ℂ i.val).comp (degreeLE ℂ (↑(2*n : ℕ))).subtype
  let f := samples n
  have hk : f.rangeRestrict.ker ≤ g.ker := by
    rw [LinearMap.ker_rangeRestrict]
    intro p hp
    exact X_pow_dvd_iff.mp (samples_kernel n p hp) _ i.isLt
  let a := f.rangeRestrict.liftOfSurjective (fun ⟨_,x,hx⟩ => ⟨x,Subtype.ext hx⟩) ⟨g,hk⟩
  obtain ⟨b,hb⟩ := LinearMap.exists_extend a
  refine ⟨fun j => b (Pi.single j 1),fun p => ?_⟩
  have he : b (f p) = g p := by
    have h := LinearMap.congr_fun hb (f.rangeRestrict p)
    change b (f p) = a (f.rangeRestrict p) at h
    rw [h]
    exact LinearMap.equivOfSurjective_apply _ _
  have hv : f p = ∑ j, (f p j) • Pi.single j (1:ℂ) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  change g p = _
  rw [← he]
  conv => lhs; rw [hv,map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_smul b _ _).trans (mul_comm _ _)

/-- A pair of reflected evaluations supplies a single rank-two matrix. -/
def reflectedSlice (n : ℕ) (a : ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun u v => a^(u.val+v.val)*(1-a)^(n+1) - (1-a)^(u.val+v.val)*a^(n+1)

theorem reflected_rank (n : ℕ) (a : ℂ) : (reflectedSlice n a).rank ≤ 2 := by
  let L : Matrix (Fin (n+1)) (Fin 2) ℂ := fun u j => ![a^u.val,(1-a)^u.val] j
  let R : Matrix (Fin 2) (Fin (n+1)) ℂ := fun j v =>
    ![a^v.val*(1-a)^(n+1),-((1-a)^v.val*a^(n+1))] j
  have he : reflectedSlice n a = L*R := by
    ext u v
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    simp [L,R,reflectedSlice,pow_add]
    ring
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

theorem reflected_mixed_upper (n : ℕ) :
    ∃ p : TupleProgram ((n+1)+(n+1)) (pairCount n) (Fin (n+1)),
      tensorOfOutput p = truncatedTensor (n+1) := by
  choose c hc using reflected_readout n
  apply (actual_mixed_iff_rank_two _).mpr
  refine ⟨c,fun j => reflectedSlice n (node j),fun j => reflected_rank _ _,fun i u v => ?_⟩
  have hm : (X : ℂ[X])^(u.val+v.val) ∈ degreeLE ℂ (↑(2*n : ℕ)) := by
    rw [mem_degreeLE,← natDegree_le_iff_degree_le,natDegree_X_pow]
    omega
  have h := hc i ⟨_,hm⟩
  simpa [truncatedTensor,samples,reflectedSlice,coeff_X_pow,eq_comm] using h

/-- Exact mixed cost at every positive length, without a separation
constraint on the actual slots. -/
theorem truncated_mixed_minimum (n : ℕ) :
    IsLeast {t | ∃ p : TupleProgram ((n+1)+(n+1)) t (Fin (n+1)),
      tensorOfOutput p = truncatedTensor (n+1)} (pairCount n) := by
  refine ⟨reflected_mixed_upper n,?_⟩
  rintro t ⟨p,hp⟩
  have h := truncated_mixed_lower p hp
  unfold pairCount
  omega

theorem truncated_five_mixed_minimum :
    IsLeast {t | ∃ p : TupleProgram 10 t (Fin 5), tensorOfOutput p = truncatedTensor 5} 7 :=
  truncated_mixed_minimum 4

end
end Incidence.BilinearTensor
