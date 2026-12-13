module

public import CRT.Algebraic.Deformation.Lifting.PricedBoundary
public import CRT.Algebraic.Deformation.Lifting.OrthogonalReconstruction

@[expose] public section

namespace Incidence.Linearized.Schur

open scoped RealInnerProductSpace

noncomputable section

variable {V X : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- Strict positivity determines an invertible private block, including
the case of a zero-dimensional private space. -/
def positiveBlockEquiv (C : X →ₗ[ℝ] X) (hC : ∀ x ≠ 0, 0 < ⟪x,C x⟫) : X ≃ₗ[ℝ] X :=
  LinearEquiv.ofInjectiveEndo C ((injective_iff_map_eq_zero C).mpr fun x hx => by
    by_contra hn
    have hh := hC x hn
    rw [hx, inner_zero_right] at hh
    exact (lt_irrefl _) hh)

def quadraticAffine (A : V →ₗ[ℝ] V) (g : V) (d : ℝ) (v : V) : ℝ :=
  ⟪v,A v⟫ + 2*⟪g,v⟫ + d

/-- The conditional minimizer of the private state, including its affine offset. -/
def conditionalState (C : X ≃ₗ[ℝ] X) (B : V →ₗ[ℝ] X) (b : X) (v : V) : X :=
  -C.symm (B v+b)

def reducedMetric (A : V →ₗ[ℝ] V) (B : V →ₗ[ℝ] X) (C : X ≃ₗ[ℝ] X) : V →ₗ[ℝ] V :=
  A - (LinearMap.adjoint B).comp (C.symm.toLinearMap.comp B)

def reducedLinear (g : V) (B : V →ₗ[ℝ] X) (C : X ≃ₗ[ℝ] X) (b : X) : V :=
  g - LinearMap.adjoint B (C.symm b)

def coupledQuadratic (A : V →ₗ[ℝ] V) (B : V →ₗ[ℝ] X) (C : X ≃ₗ[ℝ] X)
    (g : V) (b : X) (d : ℝ) (v : V) (x : X) : ℝ :=
  quadraticAffine A g d v + ⟪x,C x⟫ + 2*⟪B v+b,x⟫

omit [FiniteDimensional ℝ X] in
private theorem inverse_inner_symm (C : X ≃ₗ[ℝ] X) (hC : C.toLinearMap.IsSymmetric) (p q : X) :
    ⟪p,C.symm q⟫ = ⟪q,C.symm p⟫ := by
  have h := hC (C.symm p) (C.symm q)
  change ⟪C (C.symm p), C.symm q⟫ = ⟪C.symm p, C (C.symm q)⟫ at h
  rw [C.apply_symm_apply,C.apply_symm_apply,real_inner_comm q (C.symm p)] at h
  exact h

/-- The exact transported objective after eliminating the private block. -/
theorem coupledQuadratic_complete_square
    (A : V →ₗ[ℝ] V) (B : V →ₗ[ℝ] X) (C : X ≃ₗ[ℝ] X) (hC : C.toLinearMap.IsSymmetric)
    (g : V) (b : X) (d : ℝ) (v : V) (x : X) :
    coupledQuadratic A B C g b d v x =
      quadraticAffine (reducedMetric A B C) (reducedLinear g B C b) (d-⟪b,C.symm b⟫) v +
        ⟪x-conditionalState C B b v,C (x-conditionalState C B b v)⟫ := by
  let y := B v+b
  let z := C.symm y
  have hCz : C z = y := C.apply_symm_apply y
  have hcond : x-conditionalState C B b v = x+z := by change x - (-z) = x+z; exact sub_neg_eq_add x z
  have hz : ⟪z,C x⟫ = ⟪y,x⟫ := by
    have h := (hC z x).symm
    change ⟪z,C x⟫ = ⟪C z,x⟫ at h
    rwa [hCz] at h
  have hp :
      ⟪x-conditionalState C B b v,C (x-conditionalState C B b v)⟫ =
        ⟪x,C x⟫ + 2*⟪y,x⟫ + ⟪y,z⟫ := by
    simp only [hcond,map_add,hCz,inner_add_left,inner_add_right]
    rw [hz,real_inner_comm y x,real_inner_comm y z]
    ring
  have hr : quadraticAffine (reducedMetric A B C) (reducedLinear g B C b)
      (d-⟪b,C.symm b⟫) v = quadraticAffine A g d v - ⟪y,z⟫ := by
    simp only [quadraticAffine,reducedMetric,reducedLinear,LinearMap.sub_apply,LinearMap.comp_apply,
      LinearEquiv.coe_coe,inner_sub_right,inner_sub_left,LinearMap.adjoint_inner_right,
      LinearMap.adjoint_inner_left,y,z,map_add,inner_add_left,inner_add_right]
    rw [real_inner_comm (B v) (C.symm b), inverse_inner_symm C hC (B v) b]
    ring
  rw [hp,hr]
  change quadraticAffine A g d v+⟪x,C x⟫+2*⟪y,x⟫ = _
  ring


/-- A joint minimizer consists of a retained minimizer of the transported
objective and the unique conditional private choice. -/
theorem coupledQuadratic_minimizer_iff
    (A : V →ₗ[ℝ] V) (B : V →ₗ[ℝ] X) (C : X ≃ₗ[ℝ] X)
    (hSym : C.toLinearMap.IsSymmetric) (hPos : ∀ x ≠ 0, 0 < ⟪x,C x⟫)
    (g : V) (b : X) (d : ℝ) (S : Set V) (v : V) (hv : v ∈ S) (x : X) :
    let R := quadraticAffine (reducedMetric A B C) (reducedLinear g B C b) (d-⟪b,C.symm b⟫)
    (∀ w ∈ S, ∀ y, coupledQuadratic A B C g b d v x ≤ coupledQuadratic A B C g b d w y) ↔
      x = conditionalState C B b v ∧ ∀ w ∈ S, R v ≤ R w := by
  dsimp only
  have hn (z : X) : 0 ≤ ⟪z,C z⟫ := by
    by_cases hz : z = 0
    · simp [hz]
    · exact (hPos z hz).le
  constructor
  · intro h
    have hz := h v hv (conditionalState C B b v)
    rw [coupledQuadratic_complete_square A B C hSym, coupledQuadratic_complete_square A B C hSym,
      sub_self,map_zero,inner_zero_right,add_zero,add_le_iff_nonpos_right] at hz
    have hx : x = conditionalState C B b v := by
      by_contra he
      exact (not_lt_of_ge hz) (hPos _ (sub_ne_zero.mpr he))
    refine ⟨hx,fun w hw => ?_⟩
    have hh := h w hw (conditionalState C B b w)
    rw [hx,coupledQuadratic_complete_square A B C hSym, coupledQuadratic_complete_square A B C hSym] at hh
    simpa using hh
  · rintro ⟨rfl,h⟩ w hw y
    rw [coupledQuadratic_complete_square A B C hSym,coupledQuadratic_complete_square A B C hSym,
      sub_self,map_zero,inner_zero_right,add_zero]
    exact (h w hw).trans (le_add_of_nonneg_right (hn _))

/-- The scalar complete-square formula in an affine translate of a
finite-dimensional subspace has a unique optimizer. -/
theorem quadraticAffine_existsUnique (H : V →ₗ[ℝ] V) (hSym : H.IsSymmetric)
    (hPos : ∀ v ≠ 0, 0 < ⟪v,H v⟫) (g : V) (d : ℝ) (S : Submodule ℝ V) (v₀ : V) :
    ∃! x : S, ∀ y : S, quadraticAffine H g d (v₀+x.val) ≤ quadraticAffine H g d (v₀+y.val) := by
  let C : S →ₗ[ℝ] S := (LinearMap.adjoint S.subtype).comp (H.comp S.subtype)
  let b : S := LinearMap.adjoint S.subtype (H v₀+g)
  have hC (x y : S) : ⟪x,C y⟫ = ⟪x.val,H y.val⟫ := by
    change ⟪x, LinearMap.adjoint S.subtype (H y.val)⟫ = _
    rw [LinearMap.adjoint_inner_right]
    rfl
  have hCs : C.IsSymmetric := by
    intro x y
    rw [real_inner_comm y (C x),hC,hC,real_inner_comm (H x.val) y.val]
    exact hSym x.val y.val
  have hb (x : S) : ⟪b,x⟫ = ⟪H v₀+g,x.val⟫ := by
    rw [LinearMap.adjoint_inner_left]
    rfl
  have hCp : ∀ x ≠ (0 : S), 0 < ⟪x,C x⟫ := by
    intro x hx
    rw [hC]
    exact hPos _ (fun he => hx (Subtype.ext he))
  let E := positiveBlockEquiv C hCp
  let x₀ := -E.symm b
  have hCx : C x₀ = -b := by
    change E (-E.symm b) = -b
    simp
  have hquad (y : S) :
      quadraticAffine H g d (v₀+y.val) = quadraticAffine H g d (v₀+x₀.val) +
        ⟪y-x₀,C (y-x₀)⟫ := by
    have he (x : S) :
        quadraticAffine H g d (v₀+x.val) =
          quadraticAffine H g d v₀ + ⟪x,C x⟫ + 2*⟪b,x⟫ := by
      rw [hC,hb]
      unfold quadraticAffine
      simp only [map_add,inner_add_left,inner_add_right]
      rw [← hSym v₀ x.val, real_inner_comm (H v₀) x.val]
      ring
    have hcxy : ⟪x₀,C y⟫ = -⟪b,y⟫ := by
      rw [← hCs x₀ y,hCx,inner_neg_left]
    rw [he,he]
    simp only [map_sub,inner_sub_left,inner_sub_right,hCx,inner_neg_right,hcxy]
    rw [real_inner_comm (b : S) y,real_inner_comm (b : S) x₀]
    ring
  refine ⟨x₀,fun y => ?_, fun y hy => ?_⟩
  · rw [hquad y]
    by_cases he : y = x₀
    · simp [he]
    · exact le_add_of_nonneg_right (hCp _ (sub_ne_zero.mpr he)).le
  · have hh := hy x₀
    rw [hquad y,add_le_iff_nonpos_right] at hh
    by_contra he
    exact (not_lt_of_ge hh) (hCp _ (sub_ne_zero.mpr he))
/-- The transported metric is symmetric whenever the original diagonal
blocks are symmetric. -/
theorem reducedMetric_symmetric (A : V →ₗ[ℝ] V) (B : V →ₗ[ℝ] X) (C : X ≃ₗ[ℝ] X)
    (hA : A.IsSymmetric) (hC : C.toLinearMap.IsSymmetric) :
    (reducedMetric A B C).IsSymmetric := by
  intro v w
  simp only [reducedMetric,LinearMap.sub_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    inner_sub_left,inner_sub_right,LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_right]
  rw [hA v w,real_inner_comm (B w) (C.symm (B v)),inverse_inner_symm C hC (B v) (B w)]

/-- Positivity of the joint quadratic form gives positivity of the
transported metric by evaluating on the conditional graph. -/
theorem reducedMetric_positive (A : V →ₗ[ℝ] V) (B : V →ₗ[ℝ] X) (C : X ≃ₗ[ℝ] X)
    (hC : C.toLinearMap.IsSymmetric)
    (hPos : ∀ v x, (v,x) ≠ (0,0) → 0 < ⟪v,A v⟫+⟪x,C x⟫+2*⟪B v,x⟫) :
    ∀ v ≠ 0, 0 < ⟪v,(reducedMetric A B C) v⟫ := by
  intro v hv
  let x := conditionalState C B 0 v
  have h := hPos v x (fun he => hv (congrArg Prod.fst he))
  have hq := coupledQuadratic_complete_square A B C hC 0 0 0 v x
  change _ = _ + ⟪x-x,C (x-x)⟫ at hq
  simp [coupledQuadratic,quadraticAffine,reducedLinear] at hq
  exact hq ▸ h

/-- On an affine retained fibre the unique joint optimum is recovered
from the reduced optimizer and the conditional private state. -/
theorem coupledQuadratic_existsUnique
    (A : V →ₗ[ℝ] V) (B : V →ₗ[ℝ] X) (C : X ≃ₗ[ℝ] X)
    (hA : A.IsSymmetric) (hC : C.toLinearMap.IsSymmetric)
    (hPos : ∀ v x, (v,x) ≠ (0,0) → 0 < ⟪v,A v⟫+⟪x,C x⟫+2*⟪B v,x⟫)
    (g : V) (b : X) (d : ℝ) (S : Submodule ℝ V) (v₀ : V) :
    ∃! q : S × X, ∀ q' : S × X,
      coupledQuadratic A B C g b d (v₀+q.1.val) q.2 ≤
        coupledQuadratic A B C g b d (v₀+q'.1.val) q'.2 := by
  have hCp (x : X) (hx : x ≠ 0) : 0 < ⟪x,C x⟫ := by
    have h := hPos 0 x (fun he => hx (congrArg Prod.snd he))
    simpa using h
  obtain ⟨s,hs,hu⟩ := quadraticAffine_existsUnique (reducedMetric A B C)
    (reducedMetric_symmetric A B C hA hC) (reducedMetric_positive A B C hC hPos)
    (reducedLinear g B C b) (d-⟪b,C.symm b⟫) S v₀
  let T : Set V := Set.range (fun z : S => v₀+z.val)
  have hT (z : S) : v₀+z.val ∈ T := ⟨z,rfl⟩
  let q : S × X := (s,conditionalState C B b (v₀+s.val))
  have hm (z : S) (x : X) :
      (∀ q' : S × X,
        coupledQuadratic A B C g b d (v₀+z.val) x ≤
          coupledQuadratic A B C g b d (v₀+q'.1.val) q'.2) ↔
      x = conditionalState C B b (v₀+z.val) ∧
        ∀ y : S, quadraticAffine (reducedMetric A B C) (reducedLinear g B C b)
          (d-⟪b,C.symm b⟫) (v₀+z.val) ≤
        quadraticAffine (reducedMetric A B C) (reducedLinear g B C b)
          (d-⟪b,C.symm b⟫) (v₀+y.val) := by
    have he := coupledQuadratic_minimizer_iff A B C hC hCp g b d T (v₀+z.val) (hT z) x
    constructor
    · intro hh
      obtain ⟨h₁,h₂⟩ := he.mp (by rintro _ ⟨y,rfl⟩ w; exact hh (y,w))
      exact ⟨h₁,fun y => h₂ _ (hT y)⟩
    · intro hh
      have he' := he.mpr ⟨hh.1,by rintro _ ⟨y,rfl⟩; exact hh.2 y⟩
      exact fun q' => he' _ (hT q'.1) _
  refine ⟨q,(hm _ _).mpr ⟨rfl,hs⟩,?_⟩
  rintro ⟨z,x⟩ hz
  obtain ⟨hx,hz'⟩ := (hm z x).mp hz
  have hzs : z = s := hu z hz'
  exact Prod.ext hzs (by simpa [q,hzs] using hx)

/-- The actual force-balanced lift for an invertible private block is
the same conditional state used by the transported objective. -/
theorem conditionalState_attains_iff
    (A : V →ₗ[ℝ] V) (B : V →ₗ[ℝ] X) (C : X ≃ₗ[ℝ] X) (v f : V) :
    (system A (LinearMap.adjoint B) C.toLinearMap).Attains v f ↔
      f = reducedMetric A B C v := by
  have he (x : X) : C x = -B v ↔ x = conditionalState C B 0 v := by
    rw [show conditionalState C B 0 v = -C.symm (B v) by simp [conditionalState]]
    constructor
    · intro hx
      apply C.injective
      simpa using hx
    · rintro rfl
      simp
  constructor
  · rintro ⟨⟨x,hx⟩,hf⟩
    have hxl : C x = -B v := by
      change C x = -LinearMap.adjoint (LinearMap.adjoint B) v at hx
      simpa using hx
    have hh := (he x).mp hxl
    change LinearMap.adjoint B x + A v = f at hf
    rw [hh] at hf
    simpa [conditionalState,reducedMetric,sub_eq_add_neg,add_comm] using hf.symm
  · rintro rfl
    let x := conditionalState C B 0 v
    refine ⟨⟨x,?_⟩,?_⟩
    · change C x = -LinearMap.adjoint (LinearMap.adjoint B) v
      rw [LinearMap.adjoint_adjoint]
      exact (he x).mpr rfl
    · change LinearMap.adjoint B x + A v = _
      simp [x,conditionalState,reducedMetric,sub_eq_add_neg,add_comm]

/-- Swapping the two affine blocks preserves the objective and changes
the coupling to its adjoint. -/
theorem coupledQuadratic_swap (A : V ≃ₗ[ℝ] V) (B : V →ₗ[ℝ] X) (C : X ≃ₗ[ℝ] X)
    (g : V) (b : X) (d : ℝ) (v : V) (x : X) :
    coupledQuadratic A.toLinearMap B C g b d v x =
      coupledQuadratic C.toLinearMap (LinearMap.adjoint B) A b g d x v := by
  unfold coupledQuadratic quadraticAffine
  rw [inner_add_left,inner_add_left,LinearMap.adjoint_inner_left, real_inner_comm (B v) x]
  simp only [LinearEquiv.coe_coe]
  ring

/-- With both blocks free, either exact order reconstructs the same
joint state. The individual retained objectives are transported separately. -/
theorem coupledQuadratic_order_independent
    (A : V ≃ₗ[ℝ] V) (B : V →ₗ[ℝ] X) (C : X ≃ₗ[ℝ] X)
    (hA : A.toLinearMap.IsSymmetric) (hC : C.toLinearMap.IsSymmetric)
    (hPos : ∀ v x, (v,x) ≠ (0,0) → 0 < ⟪v,A v⟫+⟪x,C x⟫+2*⟪B v,x⟫)
    (g : V) (b : X) (d : ℝ) (v : V) (x : X)
    (hv : ∀ w, quadraticAffine (reducedMetric A.toLinearMap B C) (reducedLinear g B C b)
      (d-⟪b,C.symm b⟫) v ≤
      quadraticAffine (reducedMetric A.toLinearMap B C) (reducedLinear g B C b)
      (d-⟪b,C.symm b⟫) w)
    (hx : ∀ y, quadraticAffine (reducedMetric C.toLinearMap (LinearMap.adjoint B) A)
      (reducedLinear b (LinearMap.adjoint B) A g) (d-⟪g,A.symm g⟫) x ≤
      quadraticAffine (reducedMetric C.toLinearMap (LinearMap.adjoint B) A)
      (reducedLinear b (LinearMap.adjoint B) A g) (d-⟪g,A.symm g⟫) y) :
    (v,conditionalState C B b v) =
      (conditionalState A (LinearMap.adjoint B) g x,x) := by
  obtain ⟨q,_,hu⟩ := coupledQuadratic_existsUnique A.toLinearMap B C hA hC hPos g b d ⊤ 0
  have hCp (y : X) (hy : y ≠ 0) : 0 < ⟪y,C y⟫ := by
    simpa using hPos 0 y (fun he => hy (congrArg Prod.snd he))
  have hAp (w : V) (hw : w ≠ 0) : 0 < ⟪w,A w⟫ := by
    simpa using hPos w 0 (fun he => hw (congrArg Prod.fst he))
  have h₁ := (coupledQuadratic_minimizer_iff A.toLinearMap B C hC hCp g b d Set.univ
    v (Set.mem_univ _) (conditionalState C B b v)).mpr ⟨rfl,fun w _ => hv w⟩
  have h₂ := (coupledQuadratic_minimizer_iff C.toLinearMap (LinearMap.adjoint B) A hA hAp
    b g d Set.univ x (Set.mem_univ _) (conditionalState A (LinearMap.adjoint B) g x)).mpr
      ⟨rfl,fun y _ => hx y⟩
  let q₁ : (⊤ : Submodule ℝ V) × X := (⟨v,trivial⟩,conditionalState C B b v)
  let q₂ : (⊤ : Submodule ℝ V) × X := (⟨conditionalState A (LinearMap.adjoint B) g x,trivial⟩,x)
  have hq₁ : q₁ = q := hu q₁ (fun w => by simpa [q₁] using h₁ w.1.val (Set.mem_univ _) w.2)
  have hq₂ : q₂ = q := hu q₂ (fun w => by
    have hh := h₂ w.2 (Set.mem_univ _) w.1.val
    rw [← coupledQuadratic_swap, ← coupledQuadratic_swap] at hh
    simpa [q₂] using hh)
  exact congrArg (fun z : (⊤ : Submodule ℝ V) × X => (z.1.val,z.2)) (hq₁.trans hq₂.symm)

/-- A positive definite scalar coupling with an affine offset has its
unique optimum away from the separately optimized coordinates. -/
theorem coupled_scalar_control (x y : ℝ) :
    2*x^2+2*y^2+2*x*y-4*x-4*y =
      -8/3 + (3/2)*(x-2/3)^2 + 2*(y-(1-x/2))^2 := by ring

theorem coupled_scalar_unique_state :
    ∃! z : ℝ × ℝ, ∀ xy : ℝ × ℝ,
      2*z.1^2+2*z.2^2+2*z.1*z.2-4*z.1-4*z.2 ≤
        2*xy.1^2+2*xy.2^2+2*xy.1*xy.2-4*xy.1-4*xy.2 := by
  refine ⟨(2/3,2/3), ?_, ?_⟩
  · intro yz
    rw [coupled_scalar_control,coupled_scalar_control]
    norm_num
    nlinarith [sq_nonneg (yz.1-2/3),sq_nonneg (yz.2-(1-yz.1/2))]
  · rintro ⟨x,y⟩ h
    have hh := h (2/3,2/3)
    change 2*x^2+2*y^2+2*x*y-4*x-4*y ≤ _ at hh
    rw [coupled_scalar_control,coupled_scalar_control] at hh
    norm_num at hh
    have hx : x = 2/3 := by
      have hz : (x-2/3)^2 = 0 := by nlinarith [sq_nonneg (x-2/3),sq_nonneg (y-(1-x/2))]
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by simpa [pow_two] using hz)).elim id id)
    have hy : y = 2/3 := by
      rw [hx] at hh
      norm_num at hh
      have hz : (y-(2/3))^2 = 0 := by nlinarith [sq_nonneg (y-(2/3))]
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by simpa [pow_two] using hz)).elim id id)
    exact Prod.ext hx hy
variable {P Q : Type*}
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- Feasible exposed Schur fibres have a unique least squared seam
state, including singular blocks. The affine fibre also fixes the
prescribed exterior forces. -/
theorem exposedSeam_existsUnique_minimum (A : P →ₗ[ℝ] P) (D : Q →ₗ[ℝ] Q)
    (B : V →ₗ[ℝ] P) (E : V →ₗ[ℝ] Q) (C F : V →ₗ[ℝ] V)
    (p f : P) (q g : Q)
    (h : (system (externalBlocks A D) (interfaceBlocks B E) (C+F)).Attains
      (WithLp.toLp 2 (p,q)) (WithLp.toLp 2 (f,g))) :
    ∃! v : {v : V // (LinearMap.adjoint B p+C v)+(LinearMap.adjoint E q+F v) = 0 ∧
      B v+A p = f ∧ E v+D q = g}, ∀ w : {w : V //
        (LinearMap.adjoint B p+C w)+(LinearMap.adjoint E q+F w) = 0 ∧
        B w+A p = f ∧ E w+D q = g}, ‖v.val‖^2 ≤ ‖w.val‖^2 := by
  obtain ⟨v₀,hv₀⟩ := (shared_attains A D B E C F p q f g).mp h
  let H : V →ₗ[ℝ] V × (P × Q) := (C+F).prod (B.prod E)
  let b := (-(LinearMap.adjoint B p+LinearMap.adjoint E q),f-A p,g-D q)
  let S := H.ker
  have hfeas (v : V) :
      ((LinearMap.adjoint B p+C v)+(LinearMap.adjoint E q+F v) = 0 ∧
        B v+A p = f ∧ E v+D q = g) ↔ H v = b := by
    change _ ↔ (C v+F v,B v,E v) = b
    have he : (LinearMap.adjoint B p+C v)+(LinearMap.adjoint E q+F v) =
        (C v+F v)+(LinearMap.adjoint B p+LinearMap.adjoint E q) := by abel
    rw [he]
    constructor
    · rintro ⟨h₁,h₂,h₃⟩
      exact Prod.ext (eq_neg_iff_add_eq_zero.mpr h₁)
        (Prod.ext (eq_sub_iff_add_eq.mpr h₂) (eq_sub_iff_add_eq.mpr h₃))
    · intro hh
      have h₁ := congrArg Prod.fst hh
      have h₂ := congrArg (fun x : V × (P × Q) => x.2.1) hh
      have h₃ := congrArg (fun x : V × (P × Q) => x.2.2) hh
      exact ⟨eq_neg_iff_add_eq_zero.mp h₁,eq_sub_iff_add_eq.mp h₂,eq_sub_iff_add_eq.mp h₃⟩
  have hb := (hfeas v₀).mp hv₀
  have hplus (s : S) : H (v₀+s.val) = b := by
    rw [map_add,hb,show H s.val = 0 from s.property,add_zero]
  have hminus (w : V) (hw : H w = b) : w-v₀ ∈ S := by
    change H (w-v₀) = 0
    rw [map_sub,hw,hb,sub_self]
  obtain ⟨s,hs,huniq⟩ := quadraticAffine_existsUnique (LinearMap.id : V →ₗ[ℝ] V)
    (by intro x y; rfl)
    (by intro x hx; simpa [real_inner_self_eq_norm_sq] using sq_pos_of_pos (norm_pos_iff.mpr hx))
    (0 : V) 0 S v₀
  have hnorm (x : V) : quadraticAffine LinearMap.id (0 : V) 0 x = ‖x‖^2 := by
    simp [quadraticAffine]
  simp only [hnorm] at hs huniq
  refine ⟨⟨v₀+s.val,(hfeas _).mpr (hplus s)⟩, ?_, ?_⟩
  · intro w
    let z : S := ⟨w.val-v₀,hminus _ ((hfeas _).mp w.property)⟩
    have hrepr : v₀+z.val = w.val := by dsimp [z]; abel
    simpa [hrepr] using hs z
  · intro w hw
    let z : S := ⟨w.val-v₀,hminus _ ((hfeas _).mp w.property)⟩
    have hrepr : v₀+z.val = w.val := by dsimp [z]; abel
    have hz : z = s := huniq z (fun y => by
      rw [hrepr]
      exact hw ⟨v₀+y.val,(hfeas _).mpr (hplus y)⟩)
    exact Subtype.ext (hrepr.symm.trans (congrArg (fun x : S => v₀+x.val) hz))


end

end Incidence.Linearized.Schur
