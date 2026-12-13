module

public import CRT.Algebraic.Deformation.Lifting.LayerReflection

@[expose] public section

namespace Incidence.BilinearTensor

open Polynomial Module DiamondRepresentation DiamondRepresentation.Terminal.Presentation
noncomputable section

variable (V : Type) [AddCommGroup V] [Module ℂ V] [Module ParameterRing V]
  [IsScalarTower ℂ ParameterRing V]

def xAction : End ℂ V := (LinearMap.lsmul ParameterRing V X).restrictScalars ℂ

theorem centers_finite [FiniteDimensional ℂ V] : (spectrum ℂ (xAction V)).Finite := by
  simpa only [End.hasEigenvalue_iff_mem_spectrum,Set.ofPred_mem_eq] using
    End.finite_hasEigenvalue (xAction V)

theorem shifted_power (z : ℂ) (m : ℕ) (v : V) :
    ((xAction V - z • 1)^m) v = uniformizer z ^ m • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,pow_succ',mul_smul]
    change (X : ParameterRing) • (uniformizer z ^ m • v) - z • (uniformizer z ^ m • v) = (X - C z) • (uniformizer z ^ m • v)
    rw [sub_smul,← IsScalarTower.algebraMap_smul ParameterRing z,Polynomial.algebraMap_eq]

variable {V} {W : Type} [AddCommGroup W] [Module ℂ W] [Module ParameterRing W]
  [IsScalarTower ℂ ParameterRing W]

def extendIntertwiner (f : V →ₗ[ℂ] W) (hf : Intertwines (xAction V) (xAction W) f) :
    V →ₗ[ParameterRing] W where
  toFun := f
  map_add' := map_add f
  map_smul' p v := by
    change f (p • v) = p • f v
    induction p using Polynomial.induction_on with
    | C a =>
      rw [← Polynomial.algebraMap_eq,IsScalarTower.algebraMap_smul,
        IsScalarTower.algebraMap_smul,map_smul]
    | add p q hp hq => rw [add_smul,add_smul,map_add,hp,hq]
    | monomial n a h =>
      rw [pow_succ',mul_left_comm,mul_smul X,mul_smul X]
      exact (hf _).trans (congrArg (xAction W) h)

variable [FiniteDimensional ℂ V]

theorem module_reflection (f : V →ₗ[ParameterRing] W) :
    (∃ g : W →ₗ[ParameterRing] V, Function.LeftInverse g f) ↔
      ∀ z ∈ spectrum ℂ (xAction V), ∀ m ≤ finrank ℂ V,
      ∀ v : Ann (uniformizer z) V, (∃ w : W, uniformizer z ^ m • w = f v.val) →
        ∃ y : V, uniformizer z ^ m • y = v.val := by
  have hf : Intertwines (xAction V) (xAction W) (f.restrictScalars ℂ) :=
    fun v => map_smul f (X : ParameterRing) v
  have he : (∃ g : W →ₗ[ParameterRing] V, Function.LeftInverse g f) ↔
      HasRetraction (xAction V) (xAction W) (f.restrictScalars ℂ) := by
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨g.restrictScalars ℂ,fun v => map_smul g (X : ParameterRing) v,hg⟩
    · rintro ⟨g,hg,h⟩
      exact ⟨extendIntertwiner g hg,h⟩
  rw [he,finite_reflection _ _ _ hf]
  have h1 (z : ℂ) (v : V) : (xAction V - z • 1) v = 0 ↔ v ∈ Ann (uniformizer z) V := by
    have h := shifted_power V z 1 v
    rw [pow_one,pow_one] at h
    rw [h]; rfl
  simp only [LinearMap.mem_range,shifted_power,h1]
  constructor
  · exact fun h z hz m hm v => h z hz m hm v.val v.property
  · exact fun h z hz m hm v hv => h z hz m hm ⟨v,hv⟩


variable {M N M' N' : Type}
  [AddCommGroup M] [Module ParameterRing M] [AddCommGroup M'] [Module ParameterRing M']
  [AddCommGroup N] [Module ParameterRing N] [Module ℂ N] [IsScalarTower ℂ ParameterRing N]
  [AddCommGroup N'] [Module ParameterRing N'] [Module ℂ N'] [IsScalarTower ℂ ParameterRing N']
  [Module.IsTorsionFree ParameterRing N] [Module.IsTorsionFree ParameterRing N']
  {P : M →ₗ[ParameterRing] N} {Q : M' →ₗ[ParameterRing] N'}

/-- The actual map of first-order tensor kernels detects whether the
induced cokernel map splits. No bound on the target length is required. -/
theorem square_reflection [FiniteDimensional ℂ (Presented P)]
    (hP : Function.Injective P) (hQ : Function.Injective Q)
    (F : M →ₗ[ParameterRing] M') (G : N →ₗ[ParameterRing] N') (sq : Q.comp F = G.comp P) :
    (∃ g : Presented Q →ₗ[ParameterRing] Presented P,
      Function.LeftInverse g (P.range.mapQ Q.range G (map_relations F G sq))) ↔
    ∀ z ∈ spectrum ℂ (xAction (Presented P)), ∀ m ≤ finrank ℂ (Presented P),
      ∀ x : CyclesMod P (uniformizer z), Lifts (mapCycles F G sq _ x) m → Lifts x m := by
  rw [module_reflection]
  constructor
  · intro h z hz m hm x hx
    rw [lifts_iff hP (uniformizer_ne z)]
    rw [mapped_lifts_iff hP hQ (uniformizer_ne z)] at hx
    exact h z hz m hm _ hx
  · intro h z hz m hm v hv
    obtain ⟨x,rfl⟩ := (cycleEquiv hP (uniformizer_ne z)).surjective v
    exact (lifts_iff hP (uniformizer_ne z) x m).mp
      (h z hz m hm x ((mapped_lifts_iff hP hQ (uniformizer_ne z) F G sq x m).mpr hv))

end
end Incidence.BilinearTensor
