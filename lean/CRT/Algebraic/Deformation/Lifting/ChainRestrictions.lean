module

public import CRT.Algebraic.Deformation.Lifting.JointPencil

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix ProductWitnessTangent ProjectiveProductPrograms
noncomputable section

private theorem interpolate (a b : ℂ) (ha : a ≠ 0) (r s : ℂ) (hs : r ≠ s)
    (v : Fin 2 → ℂ) :
    ∃ x y : ℂ, ∀ i, ![a,b+r] i * x + ![a,b+s] i * y = v i := by
  have hn := sub_ne_zero.mpr hs
  refine ⟨(a*v 1 - (b+s)*v 0)/(a*(r-s)),((b+r)*v 0 - a*v 1)/(a*(r-s)),?_⟩
  intro i
  fin_cases i <;> simp <;> field_simp <;> ring

private def stagger (a b z : ℂ) (u v : Fin 2 → ℂ) : Tensor 6 6 2 :=
  fun i => !![![a,b] i,u i,0,0,0,0;
    0,![a,b+z] i,v i,0,0,0;
    0,0,![a,b+2*z] i,0,0,0;
    0,0,0,![a,b] i,0,0;
    0,0,0,0,![a,b+z] i,0;
    0,0,0,0,0,![a,b+2*z] i]

private def augmented (l r : Fin 6 → ℂ) (j : Fin 6) : Sq 6 :=
  fun p q => l p * r q + (if p = j then 1 else 0) * (if q = j then 1 else 0)

private theorem augmented_rank (l r : Fin 6 → ℂ) (j : Fin 6) :
    (augmented l r j).rank ≤ 2 := by
  have he := rank_weighted_pairs (fun _ : Unit => l) (fun _ p => if p = j then 1 else 0)
    (fun _ => r) (fun _ q => if q = j then 1 else 0) (fun _ => 1)
  unfold augmented
  simpa only [Fintype.sum_unique,one_mul,Fintype.card_unit,mul_one] using he

private theorem stagger_exact (a b z : ℂ) (ha : a ≠ 0) (hz : z ≠ 0) (u v : Fin 2 → ℂ) :
    stagger a b z u v ∈ Set.range (@tensorOfOutput 6 6 3 2) := by
  obtain ⟨e,l,h₁⟩ := interpolate a b ha 0 z hz.symm u
  obtain ⟨g,c,h₂⟩ := interpolate a b ha z (2*z) (fun h => hz (by linear_combination -h)) v
  obtain ⟨f,d,h₃⟩ := interpolate a b ha 0 (2*z) (by simpa using hz)
    (fun i => -(![a,b+z] i * (l*g)))
  simp only [add_zero] at h₁ h₃
  let A := augmented ![1,0,0,0,0,0] ![1,e,f,0,0,0] 3
  let B := augmented ![l,1,0,0,0,0] ![0,1,g,0,0,0] 4
  let C := augmented ![d,c,1,0,0,0] ![0,0,1,0,0,0] 5
  apply (actual_mixed_iff_rank_two _).mpr
  refine ⟨fun i => ![![a,b] i,![a,b+z] i,![a,b+2*z] i],![A,B,C],?_,?_⟩
  · intro j
    fin_cases j
    · exact augmented_rank _ _ _
    · exact augmented_rank _ _ _
    · exact augmented_rank _ _ _
  · intro i p q
    have he : ![a,b] i * f + (![a,b+z] i * (l*g) + ![a,b+2*z] i * d) = 0 := by
      linear_combination h₃ i
    fin_cases p <;> fin_cases q <;>
      simp [stagger,Fin.sum_univ_succ,A,B,C,augmented,h₁,h₂,he]

/-- Arbitrary linear restrictions, even with no regular slice. Perturb the
diagonal weight pairs to pairwise independent points and interpolate the
two superdiagonal entries while cancelling the top-right entry. -/
theorem chain_pair_border (w : Fin 2 → Fin 3 → ℂ) :
    (fun i => (mixedContraction chainSlices (w i) : Sq 6)) ∈
      closure (Set.range (@tensorOfOutput 6 6 3 2)) := by
  let a (z : ℂ) := if w 0 0 = 0 then z else w 0 0
  let f (z : ℂ) := stagger (a z) (w 1 0) z (fun i => w i 1) (fun i => w i 2)
  have ha : Continuous a := by
    by_cases h : w 0 0 = 0 <;> simp [a,h,continuous_const,continuous_id']
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro p
    apply continuous_pi
    intro q
    fin_cases i <;> fin_cases p <;> fin_cases q <;> simp [f,stagger] <;> fun_prop
  have he : f 0 = fun i => (mixedContraction chainSlices (w i) : Sq 6) := by
    have h : a 0 = w 0 0 := by unfold a; split <;> simp_all
    funext i p q
    fin_cases i <;> fin_cases p <;> fin_cases q <;>
      simp [f,h,stagger,mixedContraction,chainSlices,Fin.sum_univ_succ,single]
  rw [← he]
  apply closure_mono _ (hc.continuousWithinAt.mem_closure_image
    (show (0 : ℂ) ∈ closure ({0}ᶜ : Set ℂ) from dense_compl_singleton 0 0))
  rintro _ ⟨z,hz,rfl⟩
  have hn : z ≠ 0 := hz
  exact stagger_exact _ _ _ (by unfold a; split <;> assumption) hn _ _

end
end Incidence.BilinearTensor
