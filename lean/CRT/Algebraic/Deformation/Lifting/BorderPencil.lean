module

public import CRT.Algebraic.Deformation.Lifting.PencilPresentation
public import CRT.Algebraic.Deformation.Lifting.SharedFactors

@[expose] public section

namespace Incidence.BilinearTensor

open Polynomial Matrix ProductWitnessTangent ProjectiveProductPrograms
noncomputable section

variable {k t : ℕ}

private theorem specialize_line (b d : Fin k → ℂ) (f : MvPolynomial (Fin k) ℂ) :
    ∃ g : ℂ[X], ∀ z, eval z g = MvPolynomial.eval (fun i => z * b i - d i) f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨C a,by simp⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    exact ⟨u+v,by simp [hu,hv]⟩
  | mul_X p i hp =>
    obtain ⟨u,hu⟩ := hp
    exact ⟨u * (X * C (b i) - C (d i)),by intro z; rw [eval_mul,eval_sub,eval_mul,eval_X,eval_C,eval_C,hu,map_mul,MvPolynomial.eval_X]⟩

private theorem normalize_square (B : Matrix (Fin (t+t)) (Fin (t+t)) ℂ)
    (g : ℂ[X]) (c : ℂ) (hs : B.charpoly = C c * g^2)
    (hd : ∀ i j, g ∣ B.charmatrix.adjugate i j) :
    ∃ h : ℂ[X], h.Monic ∧ h.natDegree = t ∧ B.charpoly = h^2 ∧ aeval B h = 0 := by
  have hg : g ≠ 0 := fun hz => B.charpoly_monic.ne_zero (by rw [hs,hz]; simp)
  have hl : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg
  have hc := B.charpoly_monic.leadingCoeff
  rw [hs,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_pow] at hc
  let h := g * C g.leadingCoeff⁻¹
  have he : B.charpoly = h^2 := by
    have hec : c = g.leadingCoeff⁻¹ ^ 2 := by
      rw [inv_pow]
      apply eq_inv_of_mul_eq_one_left
      exact hc
    rw [hs,hec,mul_comm, map_pow]
    exact (mul_pow _ _ _).symm
  have hn := B.charpoly_natDegree_eq_dim
  rw [he,natDegree_pow,Fintype.card_fin] at hn
  refine ⟨h,monic_mul_leadingCoeff_inv hg,by omega,he,(adjugate_criterion B h he).mpr ?_⟩
  intro i j
  apply dvd_trans _ (hd i j)
  exact ⟨C g.leadingCoeff,by simp [h,mul_assoc,← map_mul,hl]⟩

/-- At any invertible combination, every second direction (including a dependent
one) has a monic half-characteristic polynomial annihilating the normalized matrix. -/
theorem border_regular_pencil (T : Tensor (t+t) (t+t) k)
    (ht : T ∈ closure (Set.range (@tensorOfOutput (t+t) (t+t) t k)))
    (b d : Fin k → ℂ) (hb : IsUnit (mixedContraction T b).det) :
    let B := (mixedContraction T b)⁻¹ * mixedContraction T d
    ∃ h : ℂ[X], h.Monic ∧ h.natDegree = t ∧ B.charpoly = h^2 ∧ aeval B h = 0 := by
  let A := mixedContraction T b
  let B := A⁻¹ * mixedContraction T d
  let e : Fin (t+t) ≃ Double t := finSumFinEquiv.symm
  let P := (A⁻¹).submatrix e.symm id
  let Q := (1 : Matrix (Fin (t+t)) (Fin (t+t)) ℂ).submatrix id e.symm
  have hr (a) : compressed P Q T a = reindex e e (A⁻¹ * mixedContraction T a) := by
    ext i j
    simp [compressed,P,Q,Matrix.mul_apply,Matrix.one_apply]
  have hi : (compressed P Q T b).det ≠ 0 := by
    rw [hr,det_reindex_self,Matrix.nonsing_inv_mul _ hb,det_one]
    exact one_ne_zero
  obtain ⟨f,c,_,_,_,hs,hd⟩ := border_shared_factor P Q T ht b hi
  let a (z : ℂ) := fun i => z * b i - d i
  have hx (z : ℂ) : A⁻¹ * mixedContraction T (a z) =
      (evalRingHom z).mapMatrix B.charmatrix := by
    have hz : mixedContraction T (a z) = z • A - mixedContraction T d := by
      ext i j
      simp [a,A,mixedContraction,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
    rw [hz,mul_sub,Matrix.mul_smul,Matrix.nonsing_inv_mul _ hb]
    ext i j
    change _ = eval z (B.charmatrix i j)
    simp [charmatrix_apply,diagonal_apply,Matrix.one_apply,apply_ite (eval z),B]
  obtain ⟨g,hg⟩ := specialize_line b d f.val
  apply normalize_square B g c
  · apply Polynomial.funext
    intro z
    have he := hs (a z)
    rw [hr,det_reindex_self,hx,← RingHom.map_det] at he
    rw [eval_mul,eval_C,eval_pow,hg]
    exact he
  · intro i j
    obtain ⟨q,hq⟩ := hd (e i) (e j)
    obtain ⟨u,hu⟩ := specialize_line b d q.val
    refine ⟨u,Polynomial.funext fun z => ?_⟩
    have he := hq (a z)
    rw [hr,hx,adjugate_reindex,← RingHom.map_adjugate] at he
    rw [eval_mul,hg,hu]
    simpa [reindex] using he

end
end Incidence.BilinearTensor
