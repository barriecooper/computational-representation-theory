module

public import CRT.Algebraic.Deformation.Lifting.PairedFrames

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix Module ProductWitnessTangent ProjectiveProductPrograms Filter Topology
noncomputable section

variable {n k t d : ℕ}

theorem projection_trace {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (e : Basis (Fin n) ℂ E) (f : E →ₗ[ℂ] E) (hf : f.comp f = f) :
    (LinearMap.toMatrix e e f).trace = (finrank ℂ f.range : ℂ) := by
  let b := finBasis ℂ f.range
  have h : f.rangeRestrict.comp f.range.subtype = LinearMap.id := by
    ext x
    obtain ⟨v,hv⟩ := x.property
    change f x.val = x.val
    rw [← hv]
    exact LinearMap.congr_fun hf v
  have h' : f.range.subtype.comp f.rangeRestrict = f := rfl
  rw [← h',LinearMap.toMatrix_comp e b e,trace_mul_comm,← LinearMap.toMatrix_comp,h,
    LinearMap.toMatrix_id,trace_one,Fintype.card_fin,h']

theorem projection_rank (P : Sq n) (hp : P * P = P) :
    P.trace = (P.rank : ℂ) := by
  have he : P.toLin'.comp P.toLin' = P.toLin' := by rw [← toLin'_mul,hp]
  have h := projection_trace (Pi.basisFun ℂ (Fin n)) P.toLin' he
  change (LinearMap.toMatrix' P.toLin').trace = _ at h
  rwa [LinearMap.toMatrix'_toLin'] at h

theorem chart_commutes {X : Fin k → Sq n}
    (h : X ∈ closure {Y | Nonempty (PairedChart Y t)})
    (a b : joint X) : a * b = b * a := by
  obtain ⟨f,hf,ha,hm⟩ := joint_section X _ a.property
  obtain ⟨g,hg,hb,hn⟩ := joint_section X _ b.property
  apply Subtype.ext
  change a.val * b.val = b.val * a.val
  rw [← ha,← hb]
  apply closure_minimal _ (isClosed_eq (hf.matrix_mul hg) (hg.matrix_mul hf)) h
  rintro Y ⟨p⟩
  obtain ⟨u,hu⟩ := p.covers _ (hm Y)
  obtain ⟨v,hv⟩ := p.covers _ (hn Y)
  change f Y * g Y = g Y * f Y
  rw [← hu,← hv,← p.product,← p.product,mul_comm]

theorem invariant_image {X : Fin k → Sq n}
    (h : X ∈ closure {Y | Nonempty (PairedChart Y t)}) (a b : joint X)
    {v : Fin n → ℂ} (hv : v ∈ LinearMap.range a.val.toLin') :
    b.val.toLin' v ∈ LinearMap.range a.val.toLin' := by
  obtain ⟨w,rfl⟩ := hv
  refine ⟨b.val.toLin' w,?_⟩
  have he : a.val * b.val = b.val * a.val := congrArg Subtype.val (chart_commutes h a b)
  simp only [toLin'_apply,mulVec_mulVec,he]

theorem border_idempotent (T : Tensor (t+t) (t+t) k) (b : Fin k → ℂ)
    (hb : IsUnit (mixedContraction T b).det)
    (ht : T ∈ closure (Set.range (@tensorOfOutput (t+t) (t+t) t k)))
    (hd : finrank ℂ (joint (chart b T)) = t)
    (a : joint (chart b T)) (ha : a * a = a) :
    a.val.rank = 2 * finrank ℂ (LinearMap.mul ℂ _ a).range := by
  let e := finBasisOfFinrankEq ℂ _ hd
  have h := (border_regular_action T b hb ht e a).1
  have he : a.val * a.val = a.val := congrArg Subtype.val ha
  have hf : (LinearMap.mul ℂ _ a).comp (LinearMap.mul ℂ _ a) = LinearMap.mul ℂ _ a := by
    apply LinearMap.ext
    intro x
    change a * (a * x) = a * x
    rw [← mul_assoc,ha]
  rw [projection_trace _ _ hf,projection_rank _ he] at h
  exact_mod_cast h

end
end Incidence.BilinearTensor
