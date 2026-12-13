module

public import CRT.Homological.Quivers.Results.Diamond.JetTor

/-!
Base change of the interacting diamond over a commutative algebra. For surjective reductions
the frame obstruction detects liftability. At the centre of a powered branch the three
surviving coordinates have equal jet length.
-/

@[expose] public section

namespace Incidence.DiamondRepresentation.Terminal

open Polynomial CategoryTheory Presentation
open scoped TensorProduct
noncomputable section

variable {R S : Type} [CommRing R] [CommRing S]

theorem frame_injective [IsDomain R] (z c : R) (hc : c+c = 1)
    (hz : z ≠ 0) (hm : z-1 ≠ 0) (hp : z+1 ≠ 0) : Function.Injective (frameMap z c hc) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  simpa [frame_kernel,hz,hm,hp,Prod.ext_iff] using hx

abbrev relationsOver (z : S) :=
  LinearMap.ker (actionLinear (sharedWeights (z*(z-1)) (z*(z+1))))

def obstructionOver (z c : S) (hc : c+c = 1) :
    relationsOver z →ₗ[S] (frameMap z c hc).ker :=
  ((pathFrame z).comp (relationsOver z).subtype).codRestrict _ fun q => by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    exact (path_factor z c hc q.val).trans (LinearMap.mem_ker.mp q.property)

theorem obstructionOver_surjective (z c : S) (hc : c+c = 1) :
    Function.Surjective (obstructionOver z c hc) := by
  intro x
  obtain ⟨q,hq⟩ := path_surjective z c hc x.val
  refine ⟨⟨q,?_⟩,Subtype.ext hq⟩
  change action (sharedWeights (z*(z-1)) (z*(z+1))) q = 0
  rw [← path_factor z c hc,hq,LinearMap.mem_ker.mp x.property]
  rfl

/-- Only one scalar needs lifting. This works even when the reduction
has no section as a ring map. -/
theorem reduction_lift [IsDomain R] (φ : R →+* S) (hs : Function.Surjective φ)
    (z c : R) (hc : c+c = 1) (hz : z ≠ 0) (hm : z-1 ≠ 0) (hp : z+1 ≠ 0)
    (q : relationsOver (φ z)) :
    q ∈ (obstructionOver (φ z) (φ c) (by rw [← map_add,hc,map_one])).ker ↔
      ∃ p : PathCoordinatesOver R, action (sharedWeights (z*(z-1)) (z*(z+1))) p = 0 ∧
        mapPaths φ p = q.val := by
  rw [LinearMap.mem_ker,← Subtype.val_inj]
  change pathFrame (φ z) q.val = 0 ↔ _
  constructor
  · intro h
    let a := q.val.2.2 0
    let b := q.val.2.2 1
    have hc' : φ c + φ c = 1 := by rw [← map_add,hc,map_one]
    have hr : (φ z-1)*a + (φ z+1)*b = 0 := congrArg (fun w : Frame S => w.2.2.2.2) h
    obtain ⟨x,hx⟩ := hs (φ c*(a+b))
    let p : PathCoordinatesOver R := (0,0,![(z+1)*x,-(z-1)*x])
    refine ⟨p,?_,?_⟩
    · rw [← path_factor z c hc]
      have he : pathFrame z p = 0 := by
        simp [pathFrame,p,Prod.ext_iff]
        ring
      rw [he,map_zero]
      rfl
    · simp only [pathFrame,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at h
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext i; simp [mapPaths,p]; exact (congrFun h.1 i).symm
      · funext i
        have h0 := congrFun h.2.1 0
        have h1 := congrFun h.2.1 1
        fin_cases i <;> simp [mapPaths,p]
        · exact h0.symm
        · exact h1.symm
        · exact h.2.2.1.symm
        · exact h.2.2.2.1.symm
      · funext i
        fin_cases i
        · change φ ((z+1)*x) = a
          rw [map_mul,map_add,map_one,hx]
          linear_combination (φ c)*hr + a*hc'
        · change φ (-(z-1)*x) = b
          rw [map_mul,map_neg,map_sub,map_one,hx]
          linear_combination -(φ c)*hr + b*hc'
  · rintro ⟨p,hp',he⟩
    rw [← path_factor z c hc] at hp'
    have h : pathFrame z p = 0 :=
      frame_injective z c hc hz hm hp (by rw [map_zero]; exact Subtype.ext hp')
    have hn : pathFrame (φ z) (mapPaths φ p) = mapFrame φ (pathFrame z p) := by
      simp [pathFrame,mapFrame,mapPaths,Function.comp_def]
      funext i; fin_cases i <;> rfl
    rw [← he,hn,h]
    simp [mapFrame,Function.comp_def]
    exact ⟨rfl,rfl⟩

abbrev ambientModule (z : R) := (sharedTerminalImage (z*(z-1)) (z*(z+1))).toSubmodule
abbrev ambientCoker (z : R) := MatrixFour R ⧸ ambientModule z
def ambientQuotient (z : R) := (ambientModule z).mkQ.comp (flatten R).symm.toLinearMap

theorem ambient_exact [IsDomain R] (z c : R) (hc : c+c = 1)
    (hz : z ≠ 0) (hm : z-1 ≠ 0) (hp : z+1 ≠ 0) :
    Function.Injective (frameDifferential z c hc) ∧
    (frameDifferential z c hc).range = (ambientQuotient z).ker ∧
    Function.Surjective (ambientQuotient z) := by
  refine ⟨fun x y h => ?_,?_,(ambientModule z).mkQ_surjective.comp (flatten R).symm.surjective⟩
  · exact (toFrame R).injective (frame_injective z c hc hz hm hp (Subtype.ext ((flatten R).injective h)))
  · rw [ambientQuotient,LinearMap.ker_comp,Submodule.ker_mkQ]
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (frameMap z c hc (toFrame R x)).property
    · intro hy
      let p : sharedTerminalImage (z*(z-1)) (z*(z+1)) := ⟨(flatten R).symm y,hy⟩
      obtain ⟨x,hx⟩ := (frame_surjective z c hc).comp (toFrame R).surjective p
      refine ⟨x,?_⟩
      exact (congrArg (fun m : sharedTerminalImage (z*(z-1)) (z*(z+1)) =>
        flatten R m.val) hx).trans ((flatten R).apply_symm_apply y)

variable [Algebra R S]

theorem base_square (z c : R) (hc : c+c = 1)
    (x : (FrameIndex → R) ⊗[R] S) :
    let φ := algebraMap R S
    freeTensor _ S ((frameDifferential z c hc).rTensor S x) =
      frameDifferential (φ z) (φ c) (by rw [← map_add,hc,map_one]) (freeTensor _ S x) := by
  let φ := algebraMap R S
  let D := frameDifferential (φ z) (φ c) (by rw [← map_add,hc,map_one])
  have h (p : FrameIndex → R) : (fun i => φ (frameDifferential z c hc p i)) =
      D (fun j => φ (p j)) := by
    have he : φ.mapMatrix (frameMap z c hc (toFrame R p)).val =
        (frameMap (φ z) (φ c) (by rw [← map_add,hc,map_one])
          (mapFrame φ (toFrame R p))).val := by
      rw [entries,entries]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mapFrame,RingHom.mapMatrix_apply]
    exact congrArg (flatten S) he
  change _ = D _
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul p y =>
    rw [LinearMap.rTensor_tmul,freeTensor_apply,freeTensor_apply]
    have ha {ι : Type} (v : ι → R) : (fun i => v i • y) = y • (fun i => φ (v i)) := by
      funext i
      rw [Pi.smul_apply,Algebra.smul_def,mul_comm]
      rfl
    rw [ha,ha,h,map_smul]

def baseKernel (z c : R) (hc : c+c = 1) (S : Type) [CommRing S] [Algebra R S] :
    let φ := algebraMap R S
    ((frameDifferential z c hc).rTensor S).ker ≃ₗ[R]
      (frameMap (φ z) (φ c) (by rw [← map_add,hc,map_one])).ker := by
  let φ := algebraMap R S
  let f := frameMap (φ z) (φ c) (by rw [← map_add,hc,map_one])
  let e := (freeTensor (R := R) FrameIndex S).trans ((toFrame S).restrictScalars R)
  refine e.ofSubmodules _ (f.ker.restrictScalars R) ?_
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply,LinearMap.mem_ker,
    ← (freeTensor (R := R) _ S).map_eq_zero_iff,base_square]
  change flatten S (f (e x)).val = 0 ↔ f (e x) = 0
  rw [LinearEquiv.map_eq_zero_iff]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

def ambientTor [IsDomain R] (z c : R) (hc : c+c = 1)
    (hz : z ≠ 0) (hm : z-1 ≠ 0) (hp : z+1 ≠ 0)
    (S : Type) [CommRing S] [Algebra R S] :
    let φ := algebraMap R S
    ((CategoryTheory.Tor' (ModuleCat R) 1).obj (ModuleCat.of R (ambientCoker z))).obj
      (ModuleCat.of R S) ≅ ModuleCat.of R
        (frameMap (φ z) (φ c) (by rw [← map_add,hc,map_one])).ker := by
  obtain ⟨hi,he,hs⟩ := ambient_exact z c hc hz hm hp
  exact torKernel _ _ hi he hs S ≪≫ (baseKernel z c hc S).toModuleIso

def relationTor [IsDomain R] (z c : R) (hc : c+c = 1)
    (hz : z ≠ 0) (hm : z-1 ≠ 0) (hp : z+1 ≠ 0)
    (S : Type) [CommRing S] [Algebra R S] :
    let φ := algebraMap R S
    ((Tor' (ModuleCat R) 1).obj (ModuleCat.of R (ambientCoker z))).obj
      (ModuleCat.of R S) ≅ ModuleCat.of R
        (relationsOver (φ z) ⧸ (obstructionOver (φ z) (φ c) (by rw [← map_add,hc,map_one])).ker) := by
  let φ := algebraMap R S
  have hc' : φ c + φ c = 1 := by rw [← map_add,hc,map_one]
  let e := (obstructionOver (φ z) (φ c) hc').quotKerEquivOfSurjective
    (obstructionOver_surjective _ _ hc')
  exact ambientTor z c hc hz hm hp S ≪≫ (e.symm.restrictScalars R).toModuleIso

def nilFrame (z : R) (c : S) (hc : c+c = 1)
    (hn : IsNilpotent (algebraMap R S z)) :
    (frameMap (algebraMap R S z) c hc).ker ≃ₗ[R] (Fin 3 → Ann z S) := by
  let y := algebraMap R S z
  have hm : IsUnit (y-1) := by simpa using hn.isUnit_one_sub.neg
  have hp : IsUnit (y+1) := by rw [add_comm]; exact hn.isUnit_one_add
  have he (x : Frame S) : frameMap y c hc x = 0 ↔
      x.1 = 0 ∧ x.2.1 = 0 ∧ x.2.2.1 ∈ Ann z S ∧ x.2.2.2.1 ∈ Ann z S ∧ x.2.2.2.2 ∈ Ann z S := by
    have h (v : S) : v ∈ Ann z S ↔ y*v = 0 := by
      change z • v = 0 ↔ _
      rw [Algebra.smul_def]
    rw [frame_kernel,h,h,h,mul_comm y (y-1),mul_comm y (y+1),mul_assoc,mul_assoc (y+1),
      hm.mul_right_eq_zero,hp.mul_right_eq_zero]
  let L (x : (frameMap y c hc).ker) : Fin 3 → Ann z S :=
    let h := (he x.val).mp x.property
    ![⟨x.val.2.2.1,h.2.2.1⟩,⟨x.val.2.2.2.1,h.2.2.2.1⟩,⟨x.val.2.2.2.2,h.2.2.2.2⟩]
  refine { toFun := L
           invFun := fun a => ⟨(0,0,(a 0).val,(a 1).val,(a 2).val),
             (he _).mpr ⟨rfl,rfl,(a 0).property,(a 1).property,(a 2).property⟩⟩
           left_inv := fun x => ?_
           right_inv := fun a => by funext i; fin_cases i <;> rfl
           map_add' := fun x y => by funext i; fin_cases i <;> rfl
           map_smul' := fun a x => by funext i; fin_cases i <;> rfl }
  · have h := (he x.val).mp x.property
    apply Subtype.ext
    exact Prod.ext h.1.symm (Prod.ext h.2.1.symm rfl)


def half : ParameterRing := C (1/2)
theorem half_add : half + half = 1 := by unfold half; rw [← C_add]; norm_num

theorem power_weights (z : ℂ) {e : ℕ} (he : 0 < e) :
    uniformizer z ^ e ≠ 0 ∧ uniformizer z ^ e - 1 ≠ 0 ∧ uniformizer z ^ e + 1 ≠ 0 := by
  refine ⟨pow_ne_zero _ (uniformizer_ne z),fun h => ?_,fun h => ?_⟩ <;>
    have hh := congrArg (eval z) h <;> simp [uniformizer,zero_pow he.ne'] at hh

theorem jet_nil (z : ℂ) {e : ℕ} (he : 0 < e) (m : ℕ) :
    IsNilpotent (algebraMap ParameterRing (Jet z m) (uniformizer z ^ e)) := by
  refine ⟨m,?_⟩
  rw [← map_pow]
  apply (modFactor_zero _ _).mpr
  rw [← pow_mul]
  exact pow_dvd_pow _ (Nat.le_mul_of_pos_left _ he)

def jetFrameEquiv (z : ℂ) {e : ℕ} (he : 0 < e) (m : ℕ) :
    let φ := algebraMap ParameterRing (Jet z m)
    (frameMap (φ (uniformizer z ^ e)) (φ half) (by rw [← map_add,half_add,map_one])).ker
      ≃ₗ[ParameterRing] (Fin 3 → Jet z (min e m)) :=
  (nilFrame _ _ _ (jet_nil z he m)).trans
    (LinearEquiv.piCongrRight fun _ => powerKernel _ (uniformizer_ne z) e m)

def poweredActionTor (z : ℂ) {e : ℕ} (he : 0 < e) (m : ℕ) :
    ((Tor' (ModuleCat ParameterRing) 1).obj
      (ModuleCat.of ParameterRing (ambientCoker (uniformizer z ^ e)))).obj
        (ModuleCat.of ParameterRing (Jet z m)) ≅
          ModuleCat.of ParameterRing (Fin 3 → Jet z (min e m)) := by
  have h := power_weights z he
  exact ambientTor _ half half_add h.1 h.2.1 h.2.2 (Jet z m) ≪≫ (jetFrameEquiv z he m).toModuleIso

theorem jet_action_dimension (z : ℂ) {e m : ℕ} (he : 0 < e) (hm : 0 < m) :
    let φ := algebraMap ParameterRing (Jet z m)
    Module.finrank ℂ (frameMap (φ (uniformizer z ^ e)) (φ half)
      (by rw [← map_add,half_add,map_one])).ker = 3*min e m := by
  have hf : 0 < Module.finrank ℂ (Jet z (min e m)) := by
    rw [jet_dimension]
    exact lt_min he hm
  let _ := Module.finite_of_finrank_pos hf
  refine ((jetFrameEquiv z he m).restrictScalars ℂ).finrank_eq.trans ?_
  rw [Module.finrank_pi_fintype ℂ (M := fun _ : Fin 3 => Jet z (min e m))]
  simp [jet_dimension]

theorem jet_lift_iff (z : ℂ) {e : ℕ} (he : 0 < e) (m : ℕ)
    (q : relationsOver (algebraMap ParameterRing (Jet z m) (uniformizer z ^ e))) :
    let φ := algebraMap ParameterRing (Jet z m)
    let w := uniformizer z ^ e
    q ∈ (obstructionOver (φ w) (φ half) (by rw [← map_add,half_add,map_one])).ker ↔
      ∃ p : PathCoordinatesOver ParameterRing,
        action (sharedWeights (w*(w-1)) (w*(w+1))) p = 0 ∧ mapPaths φ p = q.val := by
  have h := power_weights z he
  exact reduction_lift _ (Ideal.Quotient.mk_surjective) _ _ half_add h.1 h.2.1 h.2.2 q

end
end Incidence.DiamondRepresentation.Terminal
