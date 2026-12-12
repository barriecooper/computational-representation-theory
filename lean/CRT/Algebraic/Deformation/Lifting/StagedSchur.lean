module

public import CRT.Algebraic.Deformation.Lifting.SharedBoundary

@[expose] public section

namespace Incidence.Linearized.Schur

open scoped RealInnerProductSpace

noncomputable section

variable {P V W : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Treat the second component as internal and impose its zero-force
condition, retaining the first force as readout. -/
def splitSystem (T : WithLp 2 (P × V) →ₗ[ℝ] WithLp 2 (P × V)) : System ℝ V V P P :=
  let M := (WithLp.linearEquiv 2 ℝ (P × V)).toLinearMap
  let U := M.comp (T.comp (WithLp.linearEquiv 2 ℝ (P × V)).symm.toLinearMap)
  ⟨(LinearMap.snd ℝ P V).comp (U.comp (LinearMap.inr ℝ P V)),
    -(LinearMap.snd ℝ P V).comp (U.comp (LinearMap.inl ℝ P V)),
    (LinearMap.fst ℝ P V).comp (U.comp (LinearMap.inr ℝ P V)),
    (LinearMap.fst ℝ P V).comp (U.comp (LinearMap.inl ℝ P V))⟩

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] in
theorem split_attains (T : WithLp 2 (P × V) →ₗ[ℝ] WithLp 2 (P × V)) (p : P) (f : P) :
    (splitSystem T).Attains p f ↔ ∃ v : V, T (WithLp.toLp 2 (p,v)) = WithLp.toLp 2 (f,0) := by
  have ht (v : V) : T (WithLp.toLp 2 (p,v)) =
      T (WithLp.toLp 2 (p,0)) + T (WithLp.toLp 2 (0,v)) := by
    rw [← map_add]
    congr 1
    apply (WithLp.equiv 2 (P × V)).injective
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  constructor
  · rintro ⟨⟨v,hv⟩,hf⟩
    refine ⟨v,(WithLp.equiv 2 (P × V)).injective (Prod.ext ?_ ?_)⟩
    · rw [ht]
      change (T (WithLp.toLp 2 (p,0))).fst + (T (WithLp.toLp 2 (0,v))).fst = f
      exact (add_comm _ _).trans hf
    · rw [ht]
      change (T (WithLp.toLp 2 (p,0))).snd + (T (WithLp.toLp 2 (0,v))).snd = 0
      rw [show (T (WithLp.toLp 2 (0,v))).snd = -(T (WithLp.toLp 2 (p,0))).snd from hv,add_neg_cancel]
  · rintro ⟨v,hv⟩
    have hl := congrArg WithLp.fst hv
    have hr := congrArg WithLp.snd hv
    rw [ht] at hl hr
    refine ⟨⟨v,?_⟩,?_⟩
    · change (T (WithLp.toLp 2 (0,v))).snd = -(T (WithLp.toLp 2 (p,0))).snd
      exact eq_neg_of_add_eq_zero_right hr
    · change (T (WithLp.toLp 2 (0,v))).fst + (T (WithLp.toLp 2 (p,0))).fst = f
      exact (add_comm _ _).trans hl

/-- Eliminate one internal block first. The staged readout equals the
joint force relation with both internal forces zero. -/
theorem staged_attains (A : WithLp 2 (P × V) →ₗ[ℝ] WithLp 2 (P × V))
    (B : W →ₗ[ℝ] WithLp 2 (P × V)) (C : W →ₗ[ℝ] W)
    (hC : C.IsSymmetric) (h : ∀ p w, 0 ≤ energy A B C p w) (p : P) (f : P) :
    (splitSystem (P := P) (V := V) (singularEffective A B C)).Attains p f ↔
      ∃ v : V, (system A B C).Attains (WithLp.toLp 2 (p,v)) (WithLp.toLp 2 (f,0)) := by
  rw [split_attains]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v,(singular_attains_iff A B C hC h _ _).mpr hv.symm⟩
  · rintro ⟨v,hv⟩
    exact ⟨v,((singular_attains_iff A B C hC h _ _).mp hv).symm⟩

theorem staged_lift_equations (A : WithLp 2 (P × V) →ₗ[ℝ] WithLp 2 (P × V))
    (B : W →ₗ[ℝ] WithLp 2 (P × V)) (C : W →ₗ[ℝ] W)
    (hC : C.IsSymmetric) (h : ∀ p w, 0 ≤ energy A B C p w) (p : P) (f : P) :
    (splitSystem (P := P) (V := V) (singularEffective A B C)).Attains p f ↔
      ∃ (v : V) (w : W), C w + LinearMap.adjoint B (WithLp.toLp 2 (p,v)) = 0 ∧
        A (WithLp.toLp 2 (p,v)) + B w = WithLp.toLp 2 (f,0) := by
  rw [staged_attains A B C hC h]
  constructor
  · rintro ⟨v,⟨⟨w,hw⟩,hf⟩⟩
    refine ⟨v,w,eq_neg_iff_add_eq_zero.mp hw,?_⟩
    exact (add_comm _ _).trans hf
  · rintro ⟨v,w,hw,hf⟩
    exact ⟨v,⟨⟨w,eq_neg_iff_add_eq_zero.mpr hw⟩,(add_comm _ _).trans hf⟩⟩

theorem split_cross_adjoint (T : WithLp 2 (P × V) →ₗ[ℝ] WithLp 2 (P × V))
    (hT : T.IsSymmetric) (p : P) :
    LinearMap.adjoint (splitSystem T).observe p = (T (WithLp.toLp 2 (p,0))).snd := by
  let u := LinearMap.adjoint (splitSystem T).observe p
  let v := (T (WithLp.toLp 2 (p,0))).snd
  have h (w : V) : ⟪w,u⟫ = ⟪w,v⟫ := by
    dsimp [u]
    rw [LinearMap.adjoint_inner_right]
    have he := hT (WithLp.toLp 2 (0,w)) (WithLp.toLp 2 (p,0))
    rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply] at he
    change ⟪(T (WithLp.toLp 2 (0,w))).fst,p⟫ + ⟪(T (WithLp.toLp 2 (0,w))).snd,0⟫ =
      ⟪0,(T (WithLp.toLp 2 (p,0))).fst⟫ + ⟪w,v⟫ at he
    change ⟪(T (WithLp.toLp 2 (0,w))).fst,p⟫ = ⟪w,v⟫
    simpa only [inner_zero_right,inner_zero_left,add_zero,zero_add] using he
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change ⟪u-v,u-v⟫ = 0
  rw [inner_sub_right,h,sub_self]

theorem splitSystem_eq_schur (T : WithLp 2 (P × V) →ₗ[ℝ] WithLp 2 (P × V))
    (hT : T.IsSymmetric) :
    let S := splitSystem T
    S = system S.direct S.observe S.state := by
  have h : (splitSystem T).forcing = -LinearMap.adjoint (splitSystem T).observe := by
    apply LinearMap.ext
    intro p
    change -(T (WithLp.toLp 2 (p,0))).snd = -LinearMap.adjoint (splitSystem T).observe p
    rw [split_cross_adjoint T hT]
  unfold system
  cases hs : splitSystem T with
  | mk state forcing observe direct =>
    rw [hs] at h
    simp only at h
    rw [h]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] in
theorem split_internal_symmetric (T : WithLp 2 (P × V) →ₗ[ℝ] WithLp 2 (P × V))
    (hT : T.IsSymmetric) : (splitSystem T).state.IsSymmetric := by
  intro v w
  have h := hT (WithLp.toLp 2 (0,v)) (WithLp.toLp 2 (0,w))
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply] at h
  change ⟪(T (WithLp.toLp 2 (0,v))).fst,0⟫ + ⟪(T (WithLp.toLp 2 (0,v))).snd,w⟫ =
    ⟪0,(T (WithLp.toLp 2 (0,w))).fst⟫ + ⟪v,(T (WithLp.toLp 2 (0,w))).snd⟫ at h
  change ⟪(T (WithLp.toLp 2 (0,v))).snd,w⟫ = ⟪v,(T (WithLp.toLp 2 (0,w))).snd⟫
  simpa only [inner_zero_right,inner_zero_left,zero_add] using h

theorem split_energy_eq (T : WithLp 2 (P × V) →ₗ[ℝ] WithLp 2 (P × V))
    (hT : T.IsSymmetric) (p : P) (v : V) :
    let S := splitSystem T
    energy S.direct S.observe S.state p v =
      ⟪WithLp.toLp 2 (p,v),T (WithLp.toLp 2 (p,v))⟫ := by
  intro S
  change ⟪p,(T (WithLp.toLp 2 (p,0))).fst + (T (WithLp.toLp 2 (0,v))).fst⟫ +
    ⟪v,LinearMap.adjoint (splitSystem T).observe p + (T (WithLp.toLp 2 (0,v))).snd⟫ = _
  rw [split_cross_adjoint T hT,WithLp.prod_inner_apply]
  have he : T (WithLp.toLp 2 (p,v)) = T (WithLp.toLp 2 (p,0)) + T (WithLp.toLp 2 (0,v)) := by
    rw [← map_add]
    congr 1
    apply (WithLp.equiv 2 (P × V)).injective
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  rw [he]
  rfl

/-- Both stages use actual minimum-norm extensions. The checked equality
concerns the attained force, so the joint witness may have kernel ambiguity. -/
def stagedEffective (A : WithLp 2 (P × V) →ₗ[ℝ] WithLp 2 (P × V))
    (B : W →ₗ[ℝ] WithLp 2 (P × V)) (C : W →ₗ[ℝ] W) : P →ₗ[ℝ] P :=
  let S := splitSystem (singularEffective A B C)
  singularEffective S.direct S.observe S.state

theorem staged_effective_attains (A : WithLp 2 (P × V) →ₗ[ℝ] WithLp 2 (P × V))
    (B : W →ₗ[ℝ] WithLp 2 (P × V)) (C : W →ₗ[ℝ] W)
    (hA : A.IsSymmetric) (hC : C.IsSymmetric) (h : ∀ p w, 0 ≤ energy A B C p w)
    (p : P) (f : P) :
    (∃ v : V, (system A B C).Attains (WithLp.toLp 2 (p,v)) (WithLp.toLp 2 (f,0))) ↔
      f = stagedEffective A B C p := by
  let T := singularEffective A B C
  let S := splitSystem T
  have hT : T.IsSymmetric := singular_effective_symmetric A B C hA hC h
  have hs : S = system S.direct S.observe S.state := splitSystem_eq_schur T hT
  have hp : ∀ x v, 0 ≤ energy S.direct S.observe S.state x v := by
    intro x v
    rw [split_energy_eq T hT]
    exact singular_effective_nonnegative A B C hC h _
  calc
    _ ↔ S.Attains p f := (staged_attains A B C hC h p f).symm
    _ ↔ (system S.direct S.observe S.state).Attains p f := by
      exact congrArg (fun F => F.Attains p f) hs |>.to_iff
    _ ↔ _ := singular_attains_iff _ _ _ (split_internal_symmetric T hT) hp _ _


abbrev JointCoordinates (P V W : Type*) := WithLp 2 (P × WithLp 2 (V × W))
abbrev FirstStageCoordinates (P V W : Type*) := WithLp 2 (WithLp 2 (P × V) × W)

def reassociate : JointCoordinates P V W ≃ₗ[ℝ] FirstStageCoordinates P V W where
  toFun x := WithLp.toLp 2 (WithLp.toLp 2 (x.fst,x.snd.fst),x.snd.snd)
  invFun x := WithLp.toLp 2 (x.fst.fst,WithLp.toLp 2 (x.fst.snd,x.snd))
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The assembled linear force law on the boundary and the two simultaneous
internal states, transported from the first-stage block coordinates. -/
def jointForce (A : WithLp 2 (P × V) →ₗ[ℝ] WithLp 2 (P × V))
    (B : W →ₗ[ℝ] WithLp 2 (P × V)) (C : W →ₗ[ℝ] W) :
    JointCoordinates P V W →ₗ[ℝ] JointCoordinates P V W :=
  let L := WithLp.linearEquiv 2 ℝ (WithLp 2 (P × V) × W)
  let F := (A.coprod B).prod ((LinearMap.adjoint B).coprod C)
  let R := reassociate (P := P) (V := V) (W := W)
  R.symm.toLinearMap.comp (L.symm.toLinearMap.comp (F.comp (L.toLinearMap.comp R.toLinearMap)))

theorem staged_attains_joint (A : WithLp 2 (P × V) →ₗ[ℝ] WithLp 2 (P × V))
    (B : W →ₗ[ℝ] WithLp 2 (P × V)) (C : W →ₗ[ℝ] W)
    (hC : C.IsSymmetric) (h : ∀ p w, 0 ≤ energy A B C p w) (p : P) (f : P) :
    (splitSystem (P := P) (V := WithLp 2 (V × W)) (jointForce A B C)).Attains p f ↔
      (splitSystem (P := P) (V := V) (singularEffective A B C)).Attains p f := by
  rw [split_attains,staged_lift_equations A B C hC h]
  constructor
  · rintro ⟨u,hu⟩
    have he := congrArg (reassociate (P := P) (V := V) (W := W)) hu
    have h₀ := congrArg WithLp.fst he
    have h₁ := congrArg WithLp.snd he
    refine ⟨u.fst,u.snd,?_,?_⟩
    · rw [add_comm]
      exact h₁
    · exact h₀
  · rintro ⟨v,w,h₀,h₁⟩
    refine ⟨WithLp.toLp 2 (v,w), reassociate.injective ?_⟩
    apply (WithLp.equiv 2 (WithLp 2 (P × V) × W)).injective
    exact Prod.ext h₁ ((add_comm _ _).trans h₀)

theorem joint_attained_force (A : WithLp 2 (P × V) →ₗ[ℝ] WithLp 2 (P × V))
    (B : W →ₗ[ℝ] WithLp 2 (P × V)) (C : W →ₗ[ℝ] W)
    (hA : A.IsSymmetric) (hC : C.IsSymmetric) (h : ∀ p w, 0 ≤ energy A B C p w)
    (p : P) (f : P) :
    (splitSystem (P := P) (V := WithLp 2 (V × W)) (jointForce A B C)).Attains p f ↔ f = stagedEffective A B C p := by
  rw [staged_attains_joint A B C hC h,staged_attains A B C hC h,
    staged_effective_attains A B C hA hC h]


def swapInternal : JointCoordinates P V W ≃ₗ[ℝ] JointCoordinates P W V where
  toFun x := WithLp.toLp 2 (x.fst,WithLp.toLp 2 (x.snd.snd,x.snd.fst))
  invFun x := WithLp.toLp 2 (x.fst,WithLp.toLp 2 (x.snd.snd,x.snd.fst))
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem swap_joint_attains (F : JointCoordinates P V W →ₗ[ℝ] JointCoordinates P V W)
    (G : JointCoordinates P W V →ₗ[ℝ] JointCoordinates P W V)
    (h : swapInternal.toLinearMap.comp F = G.comp swapInternal.toLinearMap)
    (p f : P) :
    (splitSystem (P := P) (V := WithLp 2 (V × W)) F).Attains p f ↔
      (splitSystem (P := P) (V := WithLp 2 (W × V)) G).Attains p f := by
  rw [split_attains F,split_attains G]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨WithLp.toLp 2 (u.snd,u.fst),?_⟩
    have he := LinearMap.congr_fun h (WithLp.toLp 2 (p,u))
    change swapInternal (F (WithLp.toLp 2 (p,u))) =
      G (WithLp.toLp 2 (p,WithLp.toLp 2 (u.snd,u.fst))) at he
    rw [hu] at he
    exact he.symm
  · rintro ⟨u,hu⟩
    refine ⟨WithLp.toLp 2 (u.snd,u.fst),swapInternal.injective ?_⟩
    have he := LinearMap.congr_fun h (WithLp.toLp 2 (p,WithLp.toLp 2 (u.snd,u.fst)))
    change swapInternal (F (WithLp.toLp 2 (p,WithLp.toLp 2 (u.snd,u.fst)))) =
      G (WithLp.toLp 2 (p,u)) at he
    rw [hu] at he
    exact he

/-- Order independence under the explicit reindexing of the assembled
force law. The selected internal states can depend on the order. -/
theorem staged_order_independent
    (A : WithLp 2 (P × V) →ₗ[ℝ] WithLp 2 (P × V))
    (B : W →ₗ[ℝ] WithLp 2 (P × V)) (C : W →ₗ[ℝ] W)
    (A' : WithLp 2 (P × W) →ₗ[ℝ] WithLp 2 (P × W))
    (B' : V →ₗ[ℝ] WithLp 2 (P × W)) (C' : V →ₗ[ℝ] V)
    (hA : A.IsSymmetric) (hC : C.IsSymmetric) (h : ∀ p w, 0 ≤ energy A B C p w)
    (hA' : A'.IsSymmetric) (hC' : C'.IsSymmetric) (h' : ∀ p v, 0 ≤ energy A' B' C' p v)
    (hs : swapInternal.toLinearMap.comp (jointForce A B C) =
      (jointForce A' B' C').comp swapInternal.toLinearMap) :
    stagedEffective A B C = stagedEffective A' B' C' := by
  apply LinearMap.ext
  intro p
  apply (joint_attained_force A' B' C' hA' hC' h' p _).mp
  apply (swap_joint_attains _ _ hs p _).mp
  exact (joint_attained_force A B C hA hC h p _).mpr rfl


end

end Incidence.Linearized.Schur
