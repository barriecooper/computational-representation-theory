module

public import CRT.Algebraic.Deformation.Lifting.MinorForms

/-!
# Evaluation certificates at low-rank directions

Powers of dual linear forms interpolate independently at any independent
list of coefficient vectors. At exact budget the list comes from actual
mixed generators. No condition on unmixed coefficients is introduced.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Graded
open Matrix Module Submodule ProductWitnessTangent
variable {t n k s : ℕ} {T : Fin t → Sq n}

/-- The entire degree piece of the determinantal ideal vanishes here. -/
theorem kill {u : Fin t → ℂ} (h : (mixedContraction T u).rank ≤ 2)
    {f : Forms t} (hf : f ∈ relations T k) : f u = 0 := by
  have hc : cubics T ≤ (LinearMap.proj u : Forms t →ₗ[ℂ] ℂ).ker := by
    apply span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact vanish h p
  refine Submodule.mul_induction_on hf ?_ ?_
  · intro m hm b _
    have e : m u = 0 := hc hm
    simp [e]
  · intro _ _ a b
    simp [a,b]

private theorem linear_mem (R : (Fin t → ℂ) →ₗ[ℂ] ℂ) : (⇑R : Forms t) ∈ L t := by
  have e : (⇑R : Forms t) = ∑ i, R (Pi.single i 1) • X i := by
    funext x
    have h : ∑ i, x i • (Pi.single i 1 : Fin t → ℂ) = x := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    calc
      R x = R (∑ i, x i • (Pi.single i 1 : Fin t → ℂ)) := congrArg R h.symm
      _ = _ := by simp [map_sum,Finset.sum_apply,X,mul_comm]
  rw [e]
  exact sum_mem fun i _ => smul_mem _ _ (coord i)

/-- Evaluation on independent low-rank points bounds codimension from below. -/
theorem points (u : Fin s → Fin t → ℂ) (hi : LinearIndependent ℂ u)
    (hr : ∀ i, (mixedContraction T (u i)).rank ≤ 2) (k : ℕ) : s ≤ H T k := by
  let P := L t ^ (3+k)
  let E : P →ₗ[ℂ] (Fin s → ℂ) :=
    (LinearMap.pi fun i => (LinearMap.proj (u i) : Forms t →ₗ[ℂ] ℂ)).domRestrict P
  obtain ⟨R,hR⟩ := (Fintype.linearCombination ℂ u).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi.fintypeLinearCombination_injective)
  have ev (i : Fin s) : R (u i) = Pi.single i 1 := by
    have z := LinearMap.congr_fun hR (Pi.single i 1)
    simpa [Fintype.linearCombination_apply,Pi.single_apply,ite_smul] using z
  have sur : Function.Surjective E := by
    intro y
    let f (i : Fin s) : Forms t := fun x => R x i
    have hf (i : Fin s) : f i ∈ L t := linear_mem ((LinearMap.proj i).comp R)
    refine ⟨⟨∑ i, y i • f i ^ (3+k),sum_mem fun i _ =>
      smul_mem _ _ (pow_mem_pow _ (hf i) _)⟩,?_⟩
    funext j
    change (∑ i, y i • f i ^ (3+k)) (u j) = y j
    simp [Finset.sum_apply,f,ev,Pi.single_apply,ite_pow,zero_pow]
  have inc : relations T k ≤ E.ker.map P.subtype := by
    intro f hf
    exact ⟨⟨f,contained T k hf⟩,LinearMap.mem_ker.mpr (funext fun i => kill (hr i) hf),rfl⟩
  have b := finrank_mono inc
  rw [finrank_map_subtype_eq] at b
  have r := E.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_pi,Fintype.card_fin] at r
  change s ≤ finrank ℂ P - finrank ℂ (relations T k)
  omega

/-- Independence of the measured slices forces the generator span at exact cost. -/
theorem actual (hi : LinearIndependent ℂ T)
    (h : T ∈ Set.range (@tensorOfOutput n n t t)) (k : ℕ) : t ≤ H T k := by
  obtain ⟨M,hm,hr,e⟩ := (actual_mixed_iff_rank_two_basis (t := t) T
    ((finrank_span_eq_card hi).trans (Fintype.card_fin t))).mp h
  change span ℂ (Set.range M) = span ℂ (Set.range T) at e
  have ex (i : Fin t) : ∃ u : Fin t → ℂ, ∑ j, u j • T j = M i :=
    (mem_span_range_iff_exists_fun ℂ).mp (e ▸ (subset_span (Set.mem_range_self i) :
      M i ∈ span ℂ (Set.range M)))
  choose u hu using ex
  have eq : Fintype.linearCombination ℂ T ∘ u = M := funext fun i => by
    simp [Fintype.linearCombination_apply,hu]
  apply points u (LinearIndependent.of_comp (Fintype.linearCombination ℂ T) (by rw [eq]; exact hm))
  intro i
  rw [mix_as_sum,hu]
  exact hr i

end Incidence.BilinearTensor.Graded
