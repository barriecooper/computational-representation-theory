module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import CRT.Homological.Quivers.Results.Diamond.DiagonalSpecialization

@[expose] public section

namespace Incidence.DiamondRepresentation.Terminal.Presentation

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct
noncomputable section

variable {R M P N : Type} [AddCommGroup P] [CommRing R] [AddCommGroup M] [Module R M]
  [Module R P] [AddCommGroup N] [Module R N]

def term (R M P : Type) [AddCommGroup P] [CommRing R] [AddCommGroup M] [Module R M] [Module R P] : ℕ → ModuleCat R
  | 0 => ModuleCat.of R P
  | 1 => ModuleCat.of R M
  | _ + 2 => ModuleCat.of R (Fin 0 → R)

def differential (f : M →ₗ[R] P) : ∀ i, term R M P (i+1) ⟶ term R M P i
  | 0 => ModuleCat.ofHom f
  | _ + 1 => 0

def complex (f : M →ₗ[R] P) : ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (term R M P) (differential f) (fun n => by simp [differential])

theorem complex_d (f : M →ₗ[R] P) (n : ℕ) :
    (complex f).d (n+1) n = differential f n := ChainComplex.of_d _ _ _

theorem exact_succ (f : M →ₗ[R] P) (hf : Function.Injective f) (n : ℕ) :
    (complex f).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp)]
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  refine ⟨0,?_⟩
  rw [map_zero]
  cases n with
  | zero =>
    apply hf
    change (complex f).d (0+1) 0 x = 0 at hx
    rw [complex_d] at hx
    exact (map_zero f).trans hx.symm
  | succ n =>
    change (0 : Fin 0 → R) = _
    exact Subsingleton.elim _ _

variable (f : M →ₗ[R] P) (g : P →ₗ[R] N)

theorem d_comp (he : f.range = g.ker) :
    (complex f).d 1 0 ≫ ModuleCat.ofHom g = 0 := by
  rw [complex_d]
  ext x
  exact LinearMap.mem_ker.mp (he ▸ LinearMap.mem_range_self f x : f x ∈ g.ker)

def resolution [Module.Projective R M] [Module.Projective R P] (hf : Function.Injective f)
    (he : f.range = g.ker) (hg : Function.Surjective g) :
    ProjectiveResolution (ModuleCat.of R N) where
  complex := complex f
  projective := by
    rintro (_|_|n)
    · change Projective (ModuleCat.of R P)
      infer_instance
    · change Projective (ModuleCat.of R M)
      infer_instance
    · change Projective (ModuleCat.of R (Fin 0 → R))
      infer_instance
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom g,d_comp f g he⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros']
      · constructor
        · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
          change ((complex f).d 1 0).hom.range = g.ker
          rw [complex_d]
          exact he
        · exact (ModuleCat.epi_iff_surjective (ModuleCat.ofHom g)).mpr hg
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · exact exact_succ f hf n
      · apply ChainComplex.exactAt_succ_single_obj⟩


/-- The first derived functor in the presented (first) variable, using
the two-term projective resolution above. -/
def torKernel [Module.Projective R M] [Module.Projective R P] (hf : Function.Injective f)
    (he : f.range = g.ker) (hg : Function.Surjective g) (Y : Type)
    [AddCommGroup Y] [Module R Y] :
    ((Tor' (ModuleCat R) 1).obj (ModuleCat.of R N)).obj (ModuleCat.of R Y) ≅
      ModuleCat.of R (f.rTensor Y).ker := by
  let F := (tensoringRight (ModuleCat R)).obj (ModuleCat.of R Y)
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex f)
  let S := K.sc' 2 1 0
  have hz : S.f = 0 := by
    change F.map ((complex f).d (1+1) 1) = 0
    rw [complex_d,show differential f 1 = 0 from rfl]
    exact F.map_zero _ _
  refine (resolution f g hf he hg).isoLeftDerivedObj F 1 ≪≫
    K.homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫
    (S.asIsoHomologyπ hz).symm ≪≫ S.moduleCatCyclesIso ≪≫ ?_
  change ModuleCat.of R (F.map ((complex f).d 1 0)).hom.ker ≅ _
  rw [complex_d]
  exact Iso.refl _

/-- Tensoring multiplication by a scalar acts by the same scalar on
the second module under the left unitor. -/
theorem tensor_scalar (d : R) (Y : Type) [AddCommGroup Y] [Module R Y]
    (x : R ⊗[R] Y) :
    TensorProduct.lid R Y ((LinearMap.mulLeft R d).rTensor Y x) =
      d • TensorProduct.lid R Y x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,smul_add]
  | tmul a y => rw [LinearMap.rTensor_tmul,TensorProduct.lid_tmul,
      TensorProduct.lid_tmul,LinearMap.mulLeft_apply,mul_smul]

open Polynomial

def atPoint (z : ℂ) (X : Type) [AddCommGroup X] [Module ℂ X] : ModuleCat ParameterRing :=
  letI := Module.compHom X (evalRingHom z)
  ModuleCat.of ParameterRing X

def transport (z : ℂ) {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (e : X ≃ₗ[ℂ] Y) : atPoint z X ≅ atPoint z Y := by
  letI := Module.compHom X (evalRingHom z)
  letI := Module.compHom Y (evalRingHom z)
  exact LinearEquiv.toModuleIso ({
    __ := e.toAddEquiv
    map_smul' := fun a x => e.map_smul ((evalRingHom z) a) x
  } : X ≃ₗ[ParameterRing] Y)

theorem cyclic_range (d : R) :
    (LinearMap.mulLeft R d).range = (modFactor d).ker := by
  ext x
  rw [LinearMap.mem_ker,modFactor_zero]
  exact exists_congr fun _ => eq_comm

def scalarKernel (d : ParameterRing) (z : ℂ) :
    letI := Module.compHom ℂ (evalRingHom z)
    ModuleCat.of ParameterRing ((LinearMap.mulLeft ParameterRing d).rTensor ℂ).ker ≅
      atPoint z (LinearMap.mulLeft ℂ (d.eval z)).ker := by
  letI := Module.compHom ℂ (evalRingHom z)
  let e := TensorProduct.lid ParameterRing ℂ
  let f := (LinearMap.mulLeft ParameterRing d).rTensor ℂ
  let K := (LinearMap.mulLeft ℂ (d.eval z)).ker
  letI := Module.compHom K (evalRingHom z)
  have he (x) : f x = 0 ↔ d.eval z * e x = 0 := by
    rw [← e.map_eq_zero_iff]
    exact iff_of_eq (congrArg (· = 0) (tensor_scalar d ℂ x))
  exact LinearEquiv.toModuleIso ({
    toFun := fun x => ⟨e x.val,(he x.val).mp x.property⟩
    invFun := fun y => ⟨e.symm y.val,(he _).mpr (by rw [e.apply_symm_apply]; exact y.property)⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply _)
    map_add' := fun x y => Subtype.ext (map_add e _ _)
    map_smul' := fun a x => Subtype.ext (map_smul e a x.val)
  } : f.ker ≃ₗ[ParameterRing] K)

/-- The evaluation module is on the right. Tor' derives the left variable. -/
def cyclicTor (d : ParameterRing) (hd : d ≠ 0) (z : ℂ) :
    ((Tor' (ModuleCat ParameterRing) 1).obj (ModuleCat.of ParameterRing (Cyclic d))).obj
      (atPoint z ℂ) ≅ atPoint z (LinearMap.mulLeft ℂ (d.eval z)).ker := by
  letI := Module.compHom ℂ (evalRingHom z)
  exact torKernel (LinearMap.mulLeft ParameterRing d) (modFactor d)
    (fun _ _ h => mul_left_cancel₀ hd h) (cyclic_range d)
    (Ideal.span {d}).mkQ_surjective ℂ ≪≫ scalarKernel d z

/-- The concrete cycle projection for the shared terminal identifies
the middle homology with the derived functor, including at zero. -/
def terminalTor (z : ℂ) :
    ((Tor' (ModuleCat ParameterRing) 1).obj (ModuleCat.of ParameterRing (Cyclic (X : ParameterRing)))).obj
      (atPoint z ℂ) ≅ atPoint z
        ((row (z*(z-1)) (z*(z+1))).ker ⧸ (compareCycles z (z-1) (z+1)).ker) := by
  have h := cyclicTor X X_ne_zero z
  rw [eval_X] at h
  exact h ≪≫ transport z (homologyEquiv z (z-1) (z+1) (-1/2) (1/2) (by ring)).symm

section Finite
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def freeTensor (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type)
    [AddCommGroup Y] [Module R Y] :
    ((ι → R) ⊗[R] Y) ≃ₗ[R] (ι → Y) :=
  (TensorProduct.comm R _ _).trans (TensorProduct.piScalarRight R R Y ι)

theorem freeTensor_apply {Y : Type} [AddCommGroup Y] [Module R Y] (p : ι → R) (y : Y) :
    freeTensor ι Y (p ⊗ₜ[R] y) = fun i => p i • y := by
  simp [freeTensor]

/-- Evaluation intertwines a matrix differential with tensoring on the
right. Checking on pure tensors suffices, including for rectangular maps. -/
theorem free_square (z : ℂ) (f : (ι → ParameterRing) →ₗ[ParameterRing] (κ → ParameterRing))
    (D : (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    (h : ∀ p, (fun i => (f p i).eval z) = D (fun j => (p j).eval z)) :
    letI := Module.compHom ℂ (evalRingHom z)
    ∀ x, freeTensor κ ℂ (f.rTensor ℂ x) = D (freeTensor ι ℂ x) := by
  let _ := Module.compHom ℂ (evalRingHom z)
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul p y =>
    rw [LinearMap.rTensor_tmul,freeTensor_apply,freeTensor_apply]
    change (fun i => (f p i).eval z*y) = D (fun i => (p i).eval z*y)
    have ha {α : Type} (v : α → ParameterRing) :
        (fun i => (v i).eval z*y) = y • (fun i => (v i).eval z) := by
      funext i
      exact mul_comm _ _
    rw [ha,ha,h,map_smul]

def evaluatedKernel (z : ℂ) (f : (ι → ParameterRing) →ₗ[ParameterRing] (κ → ParameterRing))
    (D : (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    (h : ∀ p, (fun i => (f p i).eval z) = D (fun j => (p j).eval z)) :
    letI := Module.compHom ℂ (evalRingHom z)
    ModuleCat.of ParameterRing (f.rTensor ℂ).ker ≅ atPoint z D.ker := by
  letI := Module.compHom ℂ (evalRingHom z)
  let e := freeTensor (R := ParameterRing) ι ℂ
  letI := Module.compHom D.ker (evalRingHom z)
  have he (x) : f.rTensor ℂ x = 0 ↔ D (e x) = 0 := by
    rw [← (freeTensor (R := ParameterRing) κ ℂ).map_eq_zero_iff,free_square z f D h]
  exact LinearEquiv.toModuleIso ({
    toFun := fun x => ⟨e x.val,(he x.val).mp x.property⟩
    invFun := fun y => ⟨e.symm y.val,(he _).mpr (by rw [e.apply_symm_apply]; exact y.property)⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply _)
    map_add' := fun x y => Subtype.ext (map_add e _ _)
    map_smul' := fun a x => Subtype.ext (map_smul e a x.val)
  } : (f.rTensor ℂ).ker ≃ₗ[ParameterRing] D.ker)

abbrev TorAt (N : Type) [AddCommGroup N] [Module ParameterRing N] (z : ℂ) :=
  ((Tor' (ModuleCat ParameterRing) 1).obj (ModuleCat.of ParameterRing N)).obj (atPoint z ℂ)

def freeTor {Z : Type} [AddCommGroup Z] [Module ParameterRing Z] (z : ℂ)
    (f : (ι → ParameterRing) →ₗ[ParameterRing] (κ → ParameterRing))
    (g : (κ → ParameterRing) →ₗ[ParameterRing] Z)
    (hf : Function.Injective f) (he : f.range = g.ker) (hg : Function.Surjective g)
    (D : (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    (h : ∀ p, (fun i => (f p i).eval z) = D (fun j => (p j).eval z)) :
    TorAt Z z ≅ atPoint z D.ker := by
  letI := Module.compHom ℂ (evalRingHom z)
  exact torKernel f g hf he hg ℂ ≪≫ evaluatedKernel z f D h

def diagonalTor (d : ι → ParameterRing) (hd : ∀ i, d i ≠ 0) (z : ℂ) :
    TorAt (∀ i, Cyclic (d i)) z ≅ atPoint z ({i // (d i).eval z = 0} → ℂ) := by
  have he := diagonal_exact d hd
  let D := diagonalMap (fun i => (d i).eval z)
  exact freeTor z (diagonalMap d) (residue d) he.1 he.2.1 he.2.2 D
    (fun p => by funext i; simp [D,diagonalMap]) ≪≫ transport z (supportEquiv _)

end Finite
end
end Incidence.DiamondRepresentation.Terminal.Presentation
