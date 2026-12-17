module

public import CRT.Representations.Morphisms.MomentImage
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Exact table tests by dual extension -/

@[expose] public section
noncomputable section
namespace Incidence.Tables.Affine
open Finsupp Module
open scoped Classical
variable {S I J k : Type} [Field k]

def integrate : (S →₀ k) →ₗ[k] Dual k (S → k) :=
  linearCombination k (fun s => LinearMap.proj s)

theorem pairing (m : S →₀ k) (g : S → k) : integrate m g = linearCombination k g m := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single x c => simp [integrate]

theorem integrate_onto [Finite S] : Function.Surjective (integrate (S := S) (k := k)) := by
  let _ := Fintype.ofFinite S
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp
  · intro m n h
    ext x
    have e := DFunLike.congr_fun h (Pi.single x 1)
    rw [pairing,pairing] at e
    simpa [linearCombination_single_index] using e
  rw [Subspace.dual_finrank_eq,finrank_finsupp_self,finrank_pi]

def test (f : J → S → k) : (S →₀ k) →ₗ[k] (J → k) :=
  LinearMap.pi fun j => linearCombination k (f j)

theorem transpose (f : J → S → k) :
    (llift k k k J).toLinearMap.comp (test f) =
      (linearCombination k f).dualMap.comp integrate := by
  apply LinearMap.ext
  intro m
  apply lhom_ext
  intro j c
  change llift k k k J (test f m) (single j c) =
    integrate m (linearCombination k f (single j c))
  simp [pairing,test]

theorem test_range [Finite S] (f : J → S → k) :
    (LinearMap.range (test f)).map (llift k k k J).toLinearMap =
      LinearMap.range (linearCombination k f).dualMap := by
  rw [← LinearMap.range_comp,transpose,LinearMap.range_comp,
    LinearMap.range_eq_top.mpr integrate_onto,Submodule.map_top]

theorem test_rank [Finite S] (f : J → S → k) :
    finrank k (LinearMap.range (test f)) = finrank k (Submodule.span k (Set.range f)) := by
  rw [← range_linearCombination,← LinearMap.finrank_range_dualMap_eq_finrank_range (linearCombination k f),
    ← test_range]
  exact (Submodule.equivMapOfInjective (llift k k k J).toLinearMap (llift k k k J).injective _).finrank_eq

theorem test_image [Finite S] (f : J → S → k) (y : J → k) :
    y ∈ LinearMap.range (test f) ↔
      ∀ c : J →₀ k, linearCombination k f c = 0 → linearCombination k y c = 0 := by
  have h := test_range f
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker] at h
  have a : y ∈ LinearMap.range (test f) ↔
      llift k k k J y ∈ (LinearMap.ker (linearCombination k f)).dualAnnihilator := by
    rw [← h]
    exact ⟨fun e => ⟨y,e,rfl⟩,fun ⟨z,hz,e⟩ => (llift k k k J).injective e ▸ hz⟩
  rw [a,Submodule.mem_dualAnnihilator]
  have eq : llift k k k J y = linearCombination k y := by
    apply lhom_ext
    intros
    simp [mul_comm]
  rw [eq]
  rfl

end Incidence.Tables.Affine
