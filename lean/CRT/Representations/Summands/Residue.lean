module

public import CRT.Representations.Summands.Blocks

/-! # The complex residue and the radical composition test -/

@[expose] public section
noncomputable section
namespace Incidence.Summands
open LinearMap Module
variable {I : Type} {W X Y : Rep I}

theorem one_map (W : Rep I) : (1 : End ℂ W.V) ∈ Hom W W := fun _ _ => rfl

theorem fitting (h : Indecomp W) {f : End ℂ W.V} (m : f ∈ Hom W W)
    (u : ¬ IsUnit f) : IsNilpotent f := by
  obtain ⟨n,c,t⟩ := (f.eventually_isCompl_ker_pow_range_pow.and
    (Filter.eventually_gt_atTop 0)).exists
  have mn : f ^ n ∈ Hom W W := by
    clear c t
    induction n with
    | zero => rw [pow_zero]; exact one_map _
    | succ k ih => rw [pow_succ]; exact chain ih m
  rcases h.2 _ _ (stable_ker mn) (stable_range mn) c with e|e
  · exact (u ((isUnit_pow_iff t.ne').mp ((isUnit_iff_ker_eq_bot _).mpr e))).elim
  · exact ⟨n,range_eq_bot.mp e⟩

def res (W : Rep I) : End ℂ W.V →ₗ[ℂ] ℂ :=
  (finrank ℂ W.V : ℂ)⁻¹ • (Matrix.traceLinearMap _ ℂ ℂ).comp
    (toMatrixAlgEquiv (Module.finBasis ℂ W.V)).toLinearMap

theorem res_one (h : Indecomp W) : res W 1 = 1 := by
  have := h.1
  have hp : (finrank ℂ W.V : ℂ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℂ) (M := W.V)).ne'
  change _ * Matrix.trace (toMatrixAlgEquiv (Module.finBasis ℂ W.V) 1) = _
  rw [map_one,Matrix.trace_one,Fintype.card_fin,inv_mul_cancel₀ hp]

theorem singular (h : Indecomp W) {f : End ℂ W.V} (m : f ∈ Hom W W)
    (u : ¬ IsUnit f) : res W f = 0 := by
  have e := (Matrix.isNilpotent_trace_of_isNilpotent
    ((fitting h m u).map (toMatrixAlgEquiv (Module.finBasis ℂ W.V)))).eq_zero
  change _ * Matrix.trace (toMatrixAlgEquiv (Module.finBasis ℂ W.V) f) = _
  rw [e,mul_zero]

theorem res_zero (h : Indecomp W) {f : End ℂ W.V} (m : f ∈ Hom W W) :
    res W f = 0 ↔ ¬ IsUnit f := by
  refine ⟨?_,singular h m⟩
  intro z
  have := h.1
  obtain ⟨a,ha⟩ := End.exists_eigenvalue f
  rw [End.hasEigenvalue_iff,End.eigenspace_def,ne_eq,← isUnit_iff_ker_eq_bot] at ha
  have e := singular h ((Hom W W).sub_mem m ((Hom W W).smul_mem a (one_map W))) ha
  rw [map_sub,z,map_smul,res_one h,smul_eq_mul,mul_one,zero_sub,neg_eq_zero] at e
  simpa [e] using ha

theorem res_mul (h : Indecomp W) {f g : End ℂ W.V} (m : f ∈ Hom W W)
    (n : g ∈ Hom W W) : res W (f * g) = res W f * res W g := by
  have a := (Hom W W).sub_mem n ((Hom W W).smul_mem (res W g) (one_map W))
  have b := (res_zero h a).mp (by simp [res_one h])
  have e := singular h (chain m a) (by
    intro u
    apply b
    rw [isUnit_iff_ker_eq_bot,ker_eq_bot]
    exact Function.Injective.of_comp ((ker_eq_bot.mp ((isUnit_iff_ker_eq_bot _).mp u))))
  change res W (f * (g - res W g • 1)) = 0 at e
  rw [mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,smul_eq_mul,sub_eq_zero,mul_comm] at e
  exact e

def pairing (W X : Rep I) : Hom W X →ₗ[ℂ] (Hom X W →ₗ[ℂ] ℂ) where
  toFun f :=
    { toFun := fun g => res W (g.val.comp f.val)
      map_add' := by intro g k; simp [add_comp]
      map_smul' := by intro a g; simp [smul_comp] }
  map_add' := by intro f k; ext g; simp [comp_add]
  map_smul' := by intro a f; ext g; simp [comp_smul]

def mult (W X : Rep I) := finrank ℂ (range (pairing W X))

theorem inverse_map {f : End ℂ W.V} (m : f ∈ Hom W W) (u : IsUnit f) :
    ∃ g ∈ Hom W W, ∀ x, g (f x) = x := by
  have a := ker_eq_bot.mp ((isUnit_iff_ker_eq_bot _).mp u)
  let e := LinearEquiv.ofBijective f ⟨a,injective_iff_surjective.mp a⟩
  refine ⟨e.symm.toLinearMap,?_,e.symm_apply_apply⟩
  intro i x
  apply e.injective
  change e (e.symm _) = f (W.act i (e.symm x))
  rw [e.apply_symm_apply,m i]
  exact congrArg (W.act i) (e.apply_symm_apply x).symm

theorem radical (h : Indecomp W) (f : Hom W X) :
    f ∈ ker (pairing W X) ↔ ¬ ∃ g ∈ Hom X W, ∀ x, g (f.val x) = x := by
  rw [mem_ker]
  constructor
  · rintro e ⟨g,m,u⟩
    have a := DFunLike.congr_fun e (⟨g,m⟩ : Hom X W)
    change res W (g.comp f.val) = 0 at a
    rw [show g.comp f.val = 1 from LinearMap.ext u,res_one h] at a
    exact one_ne_zero a
  · intro b
    apply LinearMap.ext
    intro g
    change res W (g.val.comp f.val) = 0
    apply singular h (chain g.property f.property)
    intro u
    obtain ⟨k,t,r⟩ := inverse_map (chain g.property f.property) u
    exact b ⟨_,chain t g.property,r⟩

end Incidence.Summands
