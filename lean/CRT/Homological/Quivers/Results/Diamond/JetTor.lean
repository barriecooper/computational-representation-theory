module

public import CRT.Homological.Quivers.Results.Diamond.ActionTor
import Mathlib.RingTheory.AdjoinRoot

/-!
First-variable Tor for a cyclic or diagonal presentation against a finite jet. Multiplication
by the complementary power identifies the kernel with a shorter jet.
-/

@[expose] public section

namespace Incidence.DiamondRepresentation.Terminal.Presentation

open CategoryTheory CategoryTheory.MonoidalCategory Polynomial
open scoped TensorProduct
noncomputable section

variable {R : Type} [CommRing R]

def annihilatorMap (d : R) (Y : Type) [AddCommGroup Y] [Module R Y] : Y →ₗ[R] Y :=
  d • LinearMap.id

abbrev Ann (d : R) (Y : Type) [AddCommGroup Y] [Module R Y] := (annihilatorMap d Y).ker

def cyclicTensorKernel (d : R) (Y : Type) [AddCommGroup Y] [Module R Y] :
    ((LinearMap.mulLeft R d).rTensor Y).ker ≃ₗ[R] Ann d Y := by
  let e := TensorProduct.lid R Y
  refine e.ofSubmodules _ _ ?_
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply,LinearMap.mem_ker,LinearMap.mem_ker,
    ← e.map_eq_zero_iff,tensor_scalar]
  rfl

def cyclicBaseChange [IsDomain R] (d : R) (hd : d ≠ 0)
    (Y : Type) [AddCommGroup Y] [Module R Y] :
    ((Tor' (ModuleCat R) 1).obj (ModuleCat.of R (Cyclic d))).obj
      (ModuleCat.of R Y) ≅ ModuleCat.of R (Ann d Y) :=
  torKernel (LinearMap.mulLeft R d) (modFactor d)
    (fun _ _ h => mul_left_cancel₀ hd h) (cyclic_range d)
    (Ideal.span {d}).mkQ_surjective Y ≪≫ (cyclicTensorKernel d Y).toModuleIso

theorem ann_mod (a d x : R) :
    modFactor a x ∈ Ann d (Cyclic a) ↔ a ∣ d*x := by
  rw [← modFactor_zero]
  change d • modFactor a x = 0 ↔ modFactor a (d • x) = 0
  rw [map_smul]

variable [IsDomain R]

def factorKernel (a q d : R) (hq : q ≠ 0) (h : ∀ x, a*q ∣ d*x ↔ q ∣ x) :
    Cyclic a ≃ₗ[R] Ann d (Cyclic (a*q)) := by
  let L := (modFactor (a*q)).comp (LinearMap.mulLeft R q)
  have hl (x) : L x ∈ Ann d (Cyclic (a*q)) := (ann_mod _ _ _).mpr ((h _).mpr (dvd_mul_right _ _))
  let F := L.codRestrict _ hl
  have he : F.ker = Ideal.span {a} := by
    ext x
    rw [LinearMap.mem_ker,Ideal.mem_span_singleton,← Subtype.val_inj]
    change modFactor (a*q) (q*x) = 0 ↔ _
    rw [modFactor_zero,mul_comm a,mul_dvd_mul_iff_left hq]
  have hs : Function.Surjective F := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := (Ideal.span {a*q}).mkQ_surjective y
    obtain ⟨z,rfl⟩ := (h x).mp ((ann_mod _ _ _).mp hy)
    exact ⟨z,rfl⟩
  exact (Submodule.quotEquivOfEq _ _ he.symm).trans (F.quotKerEquivOfSurjective hs)

def powerKernel (x : R) (hx : x ≠ 0) (e m : ℕ) :
    Ann (x^e) (Cyclic (x^m)) ≃ₗ[R] Cyclic (x^(min e m)) := by
  symm
  by_cases he : e ≤ m
  · rw [min_eq_left he,show x^m = x^e*x^(m-e) by rw [← pow_add,Nat.add_sub_of_le he]]
    exact factorKernel _ _ _ (pow_ne_zero _ hx) fun y =>
      mul_dvd_mul_iff_left (pow_ne_zero _ hx)
  · have he := le_of_not_ge he
    rw [min_eq_right he]
    have h : ∀ y, x^m*1 ∣ x^e*y ↔ (1:R) ∣ y := fun y => by
      rw [mul_one]
      exact iff_of_true (dvd_mul_of_dvd_left (pow_dvd_pow x he) y) (one_dvd _)
    exact (congrArg (fun b => Cyclic (x^m) ≃ₗ[R] Ann (x^e) (Cyclic b)) (mul_one (x^m))).mp
      (factorKernel _ _ _ one_ne_zero h)


def uniformizer (z : ℂ) : ParameterRing := X - C z
abbrev Jet (z : ℂ) (m : ℕ) := Cyclic (uniformizer z ^ m)

theorem uniformizer_ne (z : ℂ) : uniformizer z ≠ 0 := X_sub_C_ne_zero _

theorem jet_dimension (z : ℂ) (m : ℕ) : Module.finrank ℂ (Jet z m) = m := by
  rw [finrank_quotient_span_eq_natDegree,natDegree_pow,uniformizer,natDegree_X_sub_C,mul_one]

def jetTor (z : ℂ) (e m : ℕ) :
    ((Tor' (ModuleCat ParameterRing) 1).obj (ModuleCat.of ParameterRing (Jet z e))).obj
      (ModuleCat.of ParameterRing (Jet z m)) ≅ ModuleCat.of ParameterRing (Jet z (min e m)) :=
  cyclicBaseChange _ (pow_ne_zero _ (uniformizer_ne z)) _ ≪≫
    (powerKernel _ (uniformizer_ne z) e m).toModuleIso

theorem kernel_dimension (z : ℂ) (e m : ℕ) :
    Module.finrank ℂ (Ann (uniformizer z ^ e) (Jet z m)) = min e m := by
  rw [((powerKernel _ (uniformizer_ne z) e m).restrictScalars ℂ).finrank_eq,jet_dimension]

def diagonalTensorKernel {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → R)
    (Y : Type) [AddCommGroup Y] [Module R Y] :
    ((diagonalMap d).rTensor Y).ker ≃ₗ[R] (∀ i, Ann (d i) Y) := by
  let f := (diagonalMap d).rTensor Y
  let e := freeTensor (R := R) ι Y
  have hs (x) (i : ι) : e (f x) i = d i • e x i := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,Pi.add_apply,Pi.add_apply,hx,hy,smul_add]
    | tmul p y =>
      unfold f e
      rw [LinearMap.rTensor_tmul,freeTensor_apply,freeTensor_apply]
      exact mul_smul _ _ _
  have he (x) : f x = 0 ↔ ∀ i, e x i ∈ Ann (d i) Y := by
    rw [← e.map_eq_zero_iff,funext_iff]
    exact forall_congr' fun i => by rw [hs]; rfl
  let L : f.ker →ₗ[R] (∀ i, Ann (d i) Y) :=
    LinearMap.pi fun i => ((LinearMap.proj i).comp (e.toLinearMap.comp f.ker.subtype)).codRestrict
      _ (fun x => (he x.val).mp x.property i)
  refine LinearEquiv.ofBijective L ⟨fun x y h => Subtype.ext (e.injective ?_),?_⟩
  · exact funext fun i => congrArg Subtype.val (congrFun h i)
  · intro y
    obtain ⟨x,hx⟩ := e.surjective (fun i => (y i).val)
    refine ⟨⟨x,(he x).mpr (fun i => by rw [hx]; exact (y i).property)⟩,?_⟩
    exact funext fun i => Subtype.ext (congrFun hx i)

def diagonalJetTor {ι : Type} [Fintype ι] [DecidableEq ι] (z : ℂ) (e : ι → ℕ) (m : ℕ) :
    ((Tor' (ModuleCat ParameterRing) 1).obj (ModuleCat.of ParameterRing (∀ i, Jet z (e i)))).obj
      (ModuleCat.of ParameterRing (Jet z m)) ≅
      ModuleCat.of ParameterRing (∀ i, Jet z (min (e i) m)) := by
  let d := fun i => uniformizer z ^ e i
  have hd := diagonal_exact d (fun _ => pow_ne_zero _ (uniformizer_ne z))
  exact torKernel (diagonalMap d) (residue d) hd.1 hd.2.1 hd.2.2 (Jet z m) ≪≫
    (diagonalTensorKernel d (Jet z m)).toModuleIso ≪≫
    (LinearEquiv.piCongrRight fun i => powerKernel _ (uniformizer_ne z) (e i) m).toModuleIso

end
end Incidence.DiamondRepresentation.Terminal.Presentation
