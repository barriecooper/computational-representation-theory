module

public import CRT.Algebraic.Deformation.Lifting.LiftSplitting

@[expose] public section

namespace Incidence.BilinearTensor

open Module LinearMap
noncomputable section

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (T : End ℂ V) (S : End ℂ W) (f : V →ₗ[ℂ] W)

theorem Intertwines.compose {U : Type} [AddCommGroup U] [Module ℂ U]
    (R : End ℂ U) (g : W →ₗ[ℂ] U) (hf : Intertwines T S f) (hg : Intertwines S R g) :
    Intertwines T R (g.comp f) := fun v => by simp only [LinearMap.comp_apply,hf v,hg (f v)]

theorem ReflectsDepth.compose {U : Type} [AddCommGroup U] [Module ℂ U]
    (R : End ℂ U) (g : W →ₗ[ℂ] U) (hf : Intertwines T S f) {d : ℕ}
    (h : ReflectsDepth T S f d) (k : ReflectsDepth S R g d) :
    ReflectsDepth T R (g.comp f) d := by
  intro z m hm v hv hv'
  apply h z m hm v hv
  exact k z m hm _ (by rw [← Intertwines.shift _ _ _ hf z v,hv,map_zero]) hv'

theorem ReflectsDepth.cancel {U : Type} [AddCommGroup U] [Module ℂ U]
    (R : End ℂ U) (g : W →ₗ[ℂ] U) (hg : Intertwines S R g) {d : ℕ}
    (h : ReflectsDepth T R (g.comp f) d) : ReflectsDepth T S f d := by
  rintro z m hm v hv ⟨w,hw⟩
  apply h z m hm v hv
  exact ⟨g w,by rw [← Intertwines.power _ _ _ (Intertwines.shift _ _ _ hg z) m w,hw]; rfl⟩

variable [FiniteDimensional ℂ V]

theorem finite_reflection (hf : Intertwines T S f) :
    HasRetraction T S f ↔ ∀ z ∈ spectrum ℂ T, ∀ m ≤ finrank ℂ V,
      ∀ v, (T - z • 1) v = 0 → f v ∈ range ((S - z • 1)^m) →
        v ∈ range ((T - z • 1)^m) := by
  rw [← reflectsDepth_iff _ _ _ hf]
  refine ⟨fun h z _ => h z,?_⟩
  intro h z m hm v hv hw
  by_cases hn : v = 0
  · rw [hn]; exact Submodule.zero_mem _
  have he : T.HasEigenvector z v := by
    refine End.hasEigenvector_iff.mpr ⟨End.mem_eigenspace_iff.mpr ?_,hn⟩
    simpa using sub_eq_zero.mp (show T v - z • v = 0 from hv)
  exact h z (End.hasEigenvalue_of_hasEigenvector he).mem_spectrum m hm v hv hw

/-- For an extension, finite reflection on the subobject detects existence
of an equivariant section of the quotient map. -/
theorem extension_section_iff {U : Type} [AddCommGroup U] [Module ℂ U]
    (R : End ℂ U) (q : W →ₗ[ℂ] U) (hf : Intertwines T S f) (hq : Intertwines S R q)
    (hi : Function.Injective f) (hs : Function.Surjective q) (he : range f = ker q) :
    ReflectsDepth T S f (finrank ℂ V) ↔
      ∃ s : U →ₗ[ℂ] W, Intertwines R S s ∧ ∀ x, q (s x) = x := by
  rw [reflectsDepth_iff _ _ _ hf]
  have hz (v) : q (f v) = 0 := LinearMap.mem_ker.mp (he ▸ (show f v ∈ range f from ⟨v,rfl⟩))
  constructor
  · rintro ⟨g,hg,hgf⟩
    obtain ⟨a,ha⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
    have ha' (x) : q (a x) = x := LinearMap.congr_fun ha x
    let s := a - f.comp (g.comp a)
    have hqs (x) : q (s x) = x := by simp [s,hz,ha']
    have hgs (x) : g (s x) = 0 := by simp [s,hgf]
    refine ⟨s,?_,hqs⟩
    intro x
    have h : s (R x) - S (s x) ∈ range f := by
      rw [he,LinearMap.mem_ker,map_sub,hqs,hq,hqs,sub_self]
    obtain ⟨v,hv⟩ := h
    have h0 := congrArg g hv
    rw [hgf,map_sub,hgs,hg,hgs,map_zero,sub_zero] at h0
    exact sub_eq_zero.mp (hv.symm.trans (by rw [h0,map_zero]))
  · rintro ⟨s,hs',hqs⟩
    obtain ⟨a,ha⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
    have ha' (x) : a (f x) = x := LinearMap.congr_fun ha x
    let g := a.comp (1 - s.comp q : End ℂ W)
    have hg (w) : f (g w) = w - s (q w) := by
      have h : w - s (q w) ∈ range f := by rw [he,LinearMap.mem_ker,map_sub,hqs,sub_self]
      obtain ⟨v,hv⟩ := h
      change f (a (w - s (q w))) = _
      rw [← hv,ha']
    refine ⟨g,?_,fun v => hi (by rw [hg,hz,map_zero,sub_zero])⟩
    intro w
    exact hi (by rw [hg,hf,hg,hq,hs',map_sub])

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem jetLayer_iff (B : Matrix ι ι ℂ) (z : ℂ) (m : ℕ) (v : ι → ℂ) :
    v ∈ jetLayer B z m ↔ (B.toLin' - z • 1) v = 0 ∧
      v ∈ range ((B.toLin' - z • 1)^m) := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨by rw [← mul_apply_eq_comp,← pow_succ']; exact hw,⟨w,rfl⟩⟩
  · rintro ⟨hv,w,rfl⟩
    exact ⟨w,by apply LinearMap.mem_ker.mpr; rw [pow_succ',mul_apply_eq_comp,hv],rfl⟩

theorem jetLayer_reflection_iff (B : Matrix ι ι ℂ) (C : Matrix κ κ ℂ)
    (p : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (hp : Intertwines B.toLin' C.toLin' p) :
    (∀ z ∈ spectrum ℂ B.toLin', ∀ m ≤ Fintype.card ι,
      ∀ v ∈ jetLayer B z 0, p v ∈ jetLayer C z m → v ∈ jetLayer B z m) ↔
      HasRetraction B.toLin' C.toLin' p := by
  rw [finite_reflection _ _ _ hp,Module.finrank_pi]
  simp only [jetLayer_iff]
  constructor
  · intro h z hz m hm v hv hw
    exact (h z hz m hm v ⟨hv,⟨v,by simp⟩⟩
      ⟨by rw [← Intertwines.shift _ _ _ hp z v,hv,map_zero],hw⟩).2
  · exact fun h z hz m hm v hv hw => ⟨hv.1,h z hz m hm v hv.1 hw.2⟩

/-- The same injective coordinate inclusion has different behavior for
a length-two chain and a pair of trivial chains. -/
theorem socle_controls :
    let i := LinearMap.inl ℂ ℂ ℂ
    let N := i.comp (LinearMap.snd ℂ ℂ ℂ)
    Function.Injective i ∧ Intertwines 0 N i ∧ ¬ ReflectsDepth 0 N i 1 ∧
      ∀ d, ReflectsDepth 0 0 i d := by
  intro i N
  refine ⟨fun _ _ h => congrArg Prod.fst h,fun v => by simp [N,i],?_,?_⟩
  · intro h
    have h' := h 0 1 le_rfl 1 (by simp) ⟨(0,1),by simp [N,i]⟩
    simp at h'
  · apply HasRetraction.reflects
    exact ⟨LinearMap.fst ℂ ℂ ℂ,fun v => by simp,fun _ => rfl⟩

end
end Incidence.BilinearTensor
