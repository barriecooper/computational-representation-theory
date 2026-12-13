module

public import CRT.Algebraic.Deformation.Lifting.TransportedQuadratic

@[expose] public section

namespace Incidence.Linearized.Schur

open scoped RealInnerProductSpace

noncomputable section

variable {V X : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]

/-- Pull back a joint objective along a feasible affine section and a
parameterization of the private nullspace. Only the latter needs curvature. -/
def compression (H : X →ₗ[ℝ] X) (J : K →ₗ[ℝ] X) : K →ₗ[ℝ] K :=
  (LinearMap.adjoint J).comp (H.comp J)

theorem compression_symmetric (H : X →ₗ[ℝ] X) (hs : H.IsSymmetric) (J : K →ₗ[ℝ] X) :
    (compression H J).IsSymmetric := by
  intro x y
  simp only [compression, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_right]
  exact hs _ _

theorem pullback_quadratic (H : X →ₗ[ℝ] X) (hs : H.IsSymmetric)
    (g x₀ : X) (d : ℝ) (L : V →ₗ[ℝ] X) (J : K →ₗ[ℝ] X)
    (hp : ∀ u ≠ 0, 0 < ⟪u,compression H J u⟫) (v : V) (u : K) :
    quadraticAffine H g d (x₀ + L v + J u) =
      coupledQuadratic (compression H L) ((LinearMap.adjoint J).comp (H.comp L))
        (positiveBlockEquiv (compression H J) hp) (LinearMap.adjoint L (H x₀ + g))
        (LinearMap.adjoint J (H x₀ + g)) (quadraticAffine H g d x₀) v u := by
  have sym (x y : X) : ⟪x,H y⟫ = ⟪H x,y⟫ := (hs x y).symm
  have comm (x y : X) : ⟪x,H y⟫ = ⟪y,H x⟫ := (sym x y).trans (real_inner_comm _ _)
  have hc : positiveBlockEquiv (compression H J) hp u = compression H J u := rfl
  rw [coupledQuadratic,hc]
  simp only [quadraticAffine,compression,LinearMap.comp_apply,map_add,
    inner_add_left,inner_add_right,LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_right]
  rw [comm (L v) x₀,comm (J u) x₀,comm (J u) (L v),sym x₀ (L v),sym x₀ (J u),sym (L v) (J u)]
  ring

/-- The actual state, independent of how the fibre was parameterized. -/
def OptimalOn (F : X → Prop) (Q : X → ℝ) (x : X) : Prop :=
  F x ∧ ∀ y, F y → Q x ≤ Q y

theorem affine_optimum (H : X →ₗ[ℝ] X) (hs : H.IsSymmetric)
    (g x₀ : X) (d : ℝ) (L : V →ₗ[ℝ] X) (J : K →ₗ[ℝ] X)
    (hp : ∀ u ≠ 0, 0 < ⟪u,compression H J u⟫) (v : V)
    (F : X → Prop) (hf : ∀ x, F x ↔ ∃ u, x = x₀ + L v + J u) :
    let C := positiveBlockEquiv (compression H J) hp
    let B := (LinearMap.adjoint J).comp (H.comp L)
    let b := LinearMap.adjoint J (H x₀ + g)
    let x := x₀ + L v + J (conditionalState C B b v)
    (∀ y, OptimalOn F (quadraticAffine H g d) y ↔ y = x) ∧
      quadraticAffine H g d x =
        quadraticAffine (reducedMetric (compression H L) B C)
          (reducedLinear (LinearMap.adjoint L (H x₀ + g)) B C b)
          (quadraticAffine H g d x₀ - ⟪b,C.symm b⟫) v := by
  intro C B b x
  let z := conditionalState C B b v
  have hC : C.toLinearMap.IsSymmetric := compression_symmetric H hs J
  let Q := quadraticAffine H g d
  let f := fun u => x₀ + L v + J u
  have diff (u : K) : Q (f u) = Q x + ⟪u-z,C (u-z)⟫ := by
    unfold Q f x
    rw [pullback_quadratic H hs g x₀ d L J hp, pullback_quadratic H hs g x₀ d L J hp,
      coupledQuadratic_complete_square _ _ C hC, coupledQuadratic_complete_square _ _ C hC]
    simp [z,B,b]
  have opt : OptimalOn F Q x := by
    refine ⟨(hf x).mpr ⟨z,rfl⟩, fun y hy => ?_⟩
    obtain ⟨u,rfl⟩ := (hf y).mp hy
    change Q x ≤ Q (f u)
    rw [diff u]
    by_cases he : u-z = 0
    · simp [he]
    exact le_add_of_nonneg_right (hp _ he).le
  constructor
  · intro y
    refine ⟨fun hy => ?_,fun e => e.symm ▸ opt⟩
    obtain ⟨u,rfl⟩ := (hf y).mp hy.1
    by_cases he : u-z = 0
    · rw [sub_eq_zero.mp he]
    have lt : Q x < Q (f u) := by rw [diff u]; exact lt_add_of_pos_right _ (hp _ he)
    exact (lt.not_ge (hy.2 x opt.1)).elim
  · unfold x
    rw [pullback_quadratic H hs g x₀ d L J hp, coupledQuadratic_complete_square _ _ C hC]
    simp [B,b]

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

omit [FiniteDimensional ℝ X] in
/-- The projected domain of M x = b + N v is exactly the preimage of
the range. A single linear section works throughout that domain. -/
theorem feasible_section (M : X →ₗ[ℝ] Y) :
    ∃ S : M.range →ₗ[ℝ] X, ∀ b : M.range, ∀ x, M x = b.val ↔
      ∃ u : M.ker, x = S b + u.val := by
  obtain ⟨S,hS⟩ := M.rangeRestrict.exists_rightInverse_of_surjective M.range_rangeRestrict
  refine ⟨S,fun b x => ?_⟩
  have he : M (S b) = b.val := congrArg Subtype.val (LinearMap.congr_fun hS b)
  constructor
  · intro hx
    exact ⟨⟨x-S b,LinearMap.mem_ker.mpr (by rw [map_sub,hx,he,sub_self])⟩,by dsimp; abel⟩
  · rintro ⟨u,rfl⟩
    rw [map_add,he,show M u.val = 0 from u.property,add_zero]

omit [FiniteDimensional ℝ X] in
open scoped ENNReal in
theorem incompatible_price (M : X →ₗ[ℝ] Y) (b : Y) (hb : b ∉ M.range)
    (cost : X → ℝ≥0∞) : (⨅ x : {x // M x = b}, cost x.val) = ⊤ := by
  let _ : IsEmpty {x // M x = b} := ⟨fun x => hb ⟨x.val,x.property⟩⟩
  simp

theorem equation_minimum (M : X →ₗ[ℝ] Y) (b : Y) (hb : b ∈ M.range)
    (H : X →ₗ[ℝ] X) (hs : H.IsSymmetric)
    (hp : ∀ x ∈ M.ker, x ≠ 0 → 0 < ⟪x,H x⟫) (g : X) (d : ℝ) :
    ∃! x, OptimalOn (fun y => M y = b) (quadraticAffine H g d) x := by
  obtain ⟨S,hS⟩ := feasible_section M
  have hc (u : M.ker) (hu : u ≠ 0) : 0 < ⟪u,compression H M.ker.subtype u⟫ := by
    rw [compression,LinearMap.comp_apply,LinearMap.adjoint_inner_right]
    exact hp _ u.property (fun he => hu (Subtype.ext he))
  have ho := (affine_optimum H hs g (S ⟨b,hb⟩) d (0 : ℝ →ₗ[ℝ] X) M.ker.subtype hc 0
    (fun y => M y = b) (by simpa using hS ⟨b,hb⟩)).1
  exact ⟨_,(ho _).mpr rfl,fun y hy => (ho y).mp hy⟩

/-- Eliminate one block of a joint problem. The retained index can
itself be a tuple. The selector is needed only on the projected domain. -/
theorem compose_minima {I Z : Type*} (F : I → Z → Prop) (Q : I → Z → ℝ)
    (s : I → Z) (hs : ∀ i, (∃ z, F i z) → OptimalOn (F i) (Q i) (s i))
    (i : I) (hi : OptimalOn (fun j => ∃ z, F j z) (fun j => Q j (s j)) i) :
    OptimalOn (fun p : I × Z => F p.1 p.2) (fun p => Q p.1 p.2) (i,s i) := by
  refine ⟨(hs i hi.1).1,?_⟩
  rintro ⟨j,z⟩ h
  exact (hi.2 j ⟨z,h⟩).trans ((hs j ⟨z,h⟩).2 z h)

theorem unique_reconstruction {Z : Type*} {F : Z → Prop} {Q : Z → ℝ}
    (h : ∃! z, OptimalOn F Q z) {x y : Z}
    (hx : OptimalOn F Q x) (hy : OptimalOn F Q y) : x = y ∧ Q x = Q y := by
  have he := h.unique hx hy
  exact ⟨he,congrArg Q he⟩

/-- With x+y=1 the least Euclidean lift costs more for the weighted metric. -/
theorem constrained_control :
    (∀ x y : ℝ, x+y = 1 → x^2+3*y^2 = 3/4+4*(y-1/4)^2) ∧
    (∀ x y : ℝ, x+y = 1 → x^2+y^2 = 1/2+2*(y-1/2)^2) ∧
    (3/4 : ℝ) < (1/2)^2 + 3*(1/2)^2 := by
  refine ⟨?_,?_,by norm_num⟩ <;> intro x y h <;> linear_combination (x-y+1)*h

variable {P Q : Type*}
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- Keep both external force equations when replacing the Euclidean price.
The interface block may be singular, even on all of V. -/
theorem weighted_seam (A : P →ₗ[ℝ] P) (D : Q →ₗ[ℝ] Q)
    (B : V →ₗ[ℝ] P) (E : V →ₗ[ℝ] Q) (C F : V →ₗ[ℝ] V)
    (p f : P) (q g : Q)
    (h : (system (externalBlocks A D) (interfaceBlocks B E) (C+F)).Attains
      (WithLp.toLp 2 (p,q)) (WithLp.toLp 2 (f,g)))
    (H : V →ₗ[ℝ] V) (hs : H.IsSymmetric) (l : V) (d : ℝ)
    (hp : ∀ v ∈ ((C+F).prod (B.prod E)).ker, v ≠ 0 → 0 < ⟪v,H v⟫) :
    ∃! v, OptimalOn (fun w =>
      (LinearMap.adjoint B p+C w)+(LinearMap.adjoint E q+F w) = 0 ∧
      B w+A p = f ∧ E w+D q = g) (quadraticAffine H l d) v := by
  obtain ⟨v,hv⟩ := (shared_attains A D B E C F p q f g).mp h
  let M := (C+F).prod (B.prod E)
  have he : (fun w =>
      (LinearMap.adjoint B p+C w)+(LinearMap.adjoint E q+F w) = 0 ∧
      B w+A p = f ∧ E w+D q = g) = (fun w => M w = M v) := by
    funext w
    change _ = ((C w+F w,B w,E w) = (C v+F v,B v,E v))
    have balance (x : V) : (LinearMap.adjoint B p+C x)+(LinearMap.adjoint E q+F x) =
        C x+F x+(LinearMap.adjoint B p+LinearMap.adjoint E q) := by abel
    rw [balance,← hv.1, balance v,← hv.2.1,← hv.2.2]
    simp [Prod.ext_iff]
  rw [he]
  exact equation_minimum M (M v) ⟨v,rfl⟩ H hs hp l d

/-- An exact elimination remembers the projected domain, transported
cost and a feasible minimizing reconstruction on every nonempty fibre. -/
structure Elimination {Z I : Type*} (F : Z → Prop) (Q : Z → ℝ)
    (G : I → Prop) (R : I → ℝ) where
  project : Z → I
  lift : I → Z
  domain : ∀ i, G i ↔ ∃ z, F z ∧ project z = i
  optimal : ∀ i, G i → OptimalOn (fun z => F z ∧ project z = i) Q (lift i)
  price : ∀ i, G i → R i = Q (lift i)

namespace Elimination

variable {Z I D E : Type*} {F : Z → Prop} {Q : Z → ℝ} {G : I → Prop} {R : I → ℝ}
  {A : D → Prop} {B : D → ℝ} {P : E → Prop} {T : E → ℝ}

theorem lower (e : Elimination F Q G R) {z : Z} (hz : F z) :
    G (e.project z) ∧ R (e.project z) ≤ Q z := by
  have hi := (e.domain _).mpr ⟨z,hz,rfl⟩
  exact ⟨hi,(e.price _ hi).trans_le ((e.optimal _ hi).2 z ⟨hz,rfl⟩)⟩

def comp (e : Elimination F Q G R) (f : Elimination G R A B) : Elimination F Q A B where
  project := f.project ∘ e.project
  lift := e.lift ∘ f.lift
  domain d := by
    rw [f.domain]
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨z,hz,rfl⟩ := (e.domain i).mp hi
      exact ⟨z,hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,(e.lower hz).1,rfl⟩
  optimal d hd := by
    obtain ⟨⟨hi,hd'⟩,hmin⟩ := f.optimal d hd
    obtain ⟨hz,he⟩ := (e.optimal _ hi).1
    refine ⟨⟨hz,(congrArg f.project he).trans hd'⟩,fun z h => ?_⟩
    exact (e.price _ hi).symm.trans_le ((hmin _ ⟨(e.lower h.1).1,h.2⟩).trans (e.lower h.1).2)
  price d hd := (f.price d hd).trans (e.price _ (f.optimal d hd).1.1)

theorem reconstruct (e : Elimination F Q G R) {i : I} (hi : OptimalOn G R i) :
    OptimalOn F Q (e.lift i) := by
  refine ⟨(e.optimal i hi.1).1.1,fun z hz => ?_⟩
  exact (e.price i hi.1).symm.trans_le ((hi.2 _ (e.lower hz).1).trans (e.lower hz).2)

/-- Two orders may use unrelated intermediate and final spaces. -/
theorem order_independent (h : ∃! z, OptimalOn F Q z)
    (e : Elimination F Q G R) (f : Elimination G R A B)
    (g : Elimination F Q P T) {d : D} {p : E}
    (hd : OptimalOn A B d) (hp : OptimalOn P T p) :
    e.lift (f.lift d) = g.lift p ∧ B d = T p := by
  have he := unique_reconstruction h ((e.comp f).reconstruct hd) (g.reconstruct hp)
  exact ⟨he.1, ((e.comp f).price _ hd.1).trans (he.2.trans (g.price _ hp.1).symm)⟩

end Elimination

/-- A concrete elimination for a retained linear observable of the joint
state. The fibre description is required only over the actual projection. -/
def affineElimination (F : X → Prop) (π : X →ₗ[ℝ] V)
    (H : X →ₗ[ℝ] X) (hs : H.IsSymmetric) (g x₀ : X) (d : ℝ)
    (L : V →ₗ[ℝ] X) (J : K →ₗ[ℝ] X)
    (hp : ∀ u ≠ 0, 0 < ⟪u,compression H J u⟫)
    (hf : ∀ v, (∃ x, F x ∧ π x = v) → ∀ x,
      (F x ∧ π x = v) ↔ ∃ u, x = x₀ + L v + J u) :
    let C := positiveBlockEquiv (compression H J) hp
    let B := (LinearMap.adjoint J).comp (H.comp L)
    let b := LinearMap.adjoint J (H x₀ + g)
    Elimination F (quadraticAffine H g d) (fun v => ∃ x, F x ∧ π x = v)
      (quadraticAffine (reducedMetric (compression H L) B C)
        (reducedLinear (LinearMap.adjoint L (H x₀ + g)) B C b)
        (quadraticAffine H g d x₀ - ⟪b,C.symm b⟫)) := by
  intro C B b
  exact {
    project := π
    lift := fun v => x₀ + L v + J (conditionalState C B b v)
    domain := fun _ => Iff.rfl
    optimal := fun v hv => ((affine_optimum H hs g x₀ d L J hp v
      (fun x => F x ∧ π x = v) (hf v hv)).1 _).mpr rfl
    price := fun v hv => (affine_optimum H hs g x₀ d L J hp v
      (fun x => F x ∧ π x = v) (hf v hv)).2.symm
  }

end
end Incidence.Linearized.Schur
