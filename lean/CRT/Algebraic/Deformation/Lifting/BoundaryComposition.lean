module

public import CRT.Algebraic.Deformation.Lifting.OperatorRelation
public import CRT.Algebraic.Deformation.Lifting.SharedBoundary

@[expose] public section

namespace Incidence.Linearized.OperatorRelation

/-- A port carries its state and force in the orientation of its own piece. -/
abbrev Port (V : Type*) := V × V

abbrev Boundary (P Q : Type*) := Port P → Port Q → Prop

def reverseForce [Neg V] (p : Port V) : Port V := (p.1, -p.2)

def glue [Neg Q] (R : Boundary P Q) (S : Boundary Q T) : Boundary P T :=
  fun p t => ∃ q, R p q ∧ S (reverseForce q) t

def wire [Neg P] : Boundary P P := fun p q => reverseForce p = q

def swap (R : Boundary P Q) : Boundary Q P := fun q p => R p q

@[simp] theorem reverseForce_twice [InvolutiveNeg V] (p : Port V) :
    reverseForce (reverseForce p) = p := by
  cases p
  simp [reverseForce]

theorem glue_assoc [Neg Q] [Neg T] (R : Boundary P Q) (S : Boundary Q T)
    (U : Boundary T V) : glue (glue R S) U = glue R (glue S U) := by
  funext p v
  apply propext
  constructor
  · rintro ⟨t, ⟨q, hr, hs⟩, hu⟩
    exact ⟨q, hr, t, hs, hu⟩
  · rintro ⟨q, hr, t, hs, hu⟩
    exact ⟨t, ⟨q, hr, hs⟩, hu⟩

@[simp] theorem glue_wire [InvolutiveNeg Q] (R : Boundary P Q) : glue R wire = R := by
  funext p q
  simp [glue, wire]

@[simp] theorem wire_glue [InvolutiveNeg P] (R : Boundary P Q) : glue wire R = R := by
  funext p q
  simp [glue, wire]

theorem swap_glue [InvolutiveNeg Q] (R : Boundary P Q) (S : Boundary Q T) :
    swap (glue R S) = glue (swap S) (swap R) := by
  funext t p
  apply propext
  constructor
  · rintro ⟨q, hr, hs⟩
    exact ⟨reverseForce q, hs, by simpa [swap] using hr⟩
  · rintro ⟨q, hs, hr⟩
    exact ⟨reverseForce q, hr, by simpa [swap] using hs⟩

/-- Composable pairs project to a submodule on the two external ports,
so the result can be used as an input to another linear composition. -/
def glueSubmodule {P Q T : Type*}
    [AddCommGroup P] [Module ℝ P] [AddCommGroup Q] [Module ℝ Q] [AddCommGroup T] [Module ℝ T]
    (R : Submodule ℝ (Port P × Port Q)) (S : Submodule ℝ (Port Q × Port T)) :
    Submodule ℝ (Port P × Port T) where
  carrier := {s | glue (fun p q => (p,q) ∈ R) (fun q t => (q,t) ∈ S) s.1 s.2}
  zero_mem' := by
    refine ⟨0, R.zero_mem, ?_⟩
    have h : reverseForce (0 : Port Q) = 0 := by
      apply Prod.ext <;> simp [reverseForce]
    rw [h]
    exact S.zero_mem
  add_mem' := by
    rintro ⟨p,t⟩ ⟨p',t'⟩ ⟨q,hq,ht⟩ ⟨q',hq',ht'⟩
    refine ⟨q+q', R.add_mem hq hq', ?_⟩
    simpa [reverseForce, neg_add, add_comm] using S.add_mem ht ht'
  smul_mem' := by
    rintro a ⟨p,t⟩ ⟨q,hq,ht⟩
    refine ⟨a • q, R.smul_mem a hq, ?_⟩
    simpa [reverseForce, smul_neg] using S.smul_mem a ht


noncomputable section
open scoped RealInnerProductSpace

variable {P Q V : Type*}
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The two exposed force blocks of the actual quadratic system before elimination. -/
def exposed (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P) (C : V →ₗ[ℝ] V) :
    Boundary P V :=
  fun p v => B v.1 + A p.1 = p.2 ∧ LinearMap.adjoint B p.1 + C v.1 = v.2

theorem glue_exposed_iff (A : P →ₗ[ℝ] P) (D : Q →ₗ[ℝ] Q)
    (B : V →ₗ[ℝ] P) (E : V →ₗ[ℝ] Q) (C F : V →ₗ[ℝ] V)
    (p : Port P) (q : Port Q) :
    glue (exposed A B C) (swap (exposed D E F)) p q ↔
      (Schur.system (Schur.externalBlocks A D) (Schur.interfaceBlocks B E) (C + F)).Attains
        (WithLp.toLp 2 (p.1, q.1)) (WithLp.toLp 2 (p.2, q.2)) := by
  rw [Schur.shared_attains]
  constructor
  · rintro ⟨⟨v, u⟩, ⟨hp, hu⟩, hq, hv⟩
    change LinearMap.adjoint E q.1 + F v = -u at hv
    exact ⟨v, by rw [hu, hv, add_neg_cancel], hp, hq⟩
  · rintro ⟨v, hv, hp, hq⟩
    exact ⟨(v, LinearMap.adjoint B p.1 + C v), ⟨hp, rfl⟩, hq,
      eq_neg_of_add_eq_zero_left (by simpa [reverseForce, add_comm] using hv)⟩

/-- The alternating pairing is linear in its second port. -/
def alternatingLinear {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (p : Port W) : Port W →ₗ[ℝ] ℝ :=
  ((innerSL ℝ p.1).toLinearMap.comp (LinearMap.snd ℝ W W)) -
    ((innerSL ℝ p.2).toLinearMap.comp (LinearMap.fst ℝ W W))

@[simp] theorem alternatingLinear_apply {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (p q : Port W) : alternatingLinear p q = alternating p q := rfl

def reverseLinear {W : Type*} [AddCommGroup W] [Module ℝ W] : Port W →ₗ[ℝ] Port W :=
  (LinearMap.fst ℝ W W).prod (-LinearMap.snd ℝ W W)

@[simp] theorem reverseLinear_apply {W : Type*} [AddCommGroup W] [Module ℝ W]
    (p : Port W) : reverseLinear p = reverseForce p := rfl

theorem alternating_reverse_right {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (p q : Port W) :
    alternating p (reverseForce q) = -alternating (reverseForce p) q := by
  simp [alternating, reverseForce, sub_eq_add_neg, add_comm]

private theorem exists_alternatingLinear (f : Port V →ₗ[ℝ] ℝ) :
    ∃ p, alternatingLinear p = f := by
  let f₁ := (f.comp (LinearMap.inl ℝ V V)).toContinuousLinearMap
  let f₂ := (f.comp (LinearMap.inr ℝ V V)).toContinuousLinearMap
  refine ⟨((InnerProductSpace.toDual ℝ V).symm f₂, -(InnerProductSpace.toDual ℝ V).symm f₁), ?_⟩
  apply LinearMap.ext
  rintro ⟨x,y⟩
  rw [alternatingLinear_apply]
  change ⟪(InnerProductSpace.toDual ℝ V).symm f₂,y⟫ -
    ⟪-(InnerProductSpace.toDual ℝ V).symm f₁,x⟫ = f (x,y)
  rw [inner_neg_left, InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
  change f (0,y) - -f (x,0) = f (x,y)
  rw [sub_neg_eq_add, ← map_add]
  simp [add_comm]

/-- Self-annihilation in the outward-force convention, using the sum
of the port forms. A wire is the graph of force reversal. -/
def IsLagrangian {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (R : Boundary X Y) : Prop :=
  ∀ p q, R p q ↔ ∀ p' q', R p' q' → alternating p p' + alternating q q' = 0

omit [FiniteDimensional ℝ V] in
theorem wire_isLagrangian : IsLagrangian (wire : Boundary V V) := by
  intro p q
  change reverseForce p = q ↔ _
  constructor
  · rintro rfl r s rfl
    rw [alternating_reverse_right, reverseForce_twice, add_neg_cancel]
  · intro h
    have hz (r : Port V) := h r (reverseForce r) rfl
    have h₁ := hz (0, p.1 - q.1)
    have h₂ := hz (p.2 + q.2, 0)
    simp [alternating, reverseForce] at h₁ h₂
    rw [← neg_sub p.1 q.1, inner_neg_right] at h₁
    have he₁ : p.1 - q.1 = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp (by
      rw [inner_sub_left]
      linarith)
    have he₂ : p.2 + q.2 = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp (by
      rw [inner_add_left]
      linarith)
    exact Prod.ext (sub_eq_zero.mp he₁) (eq_neg_of_add_eq_zero_left (add_comm p.2 q.2 ▸ he₂)).symm

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] in
/-- Composition is self-annihilating. The annihilator functional descends
through the interface discrepancy and extends over the whole interface. -/
theorem glue_isLagrangian
    (R : Submodule ℝ (Port P × Port V)) (S : Submodule ℝ (Port V × Port Q))
    (hR : IsLagrangian (fun p v => (p,v) ∈ R))
    (hS : IsLagrangian (fun v q => (v,q) ∈ S)) :
    IsLagrangian (glue (fun p v => (p,v) ∈ R) (fun v q => (v,q) ∈ S)) := by
  intro p q
  constructor
  · rintro ⟨v, hv, hw⟩ p' q' ⟨v', hv', hw'⟩
    have h₁ := (hR p v).mp hv p' v' hv'
    have h₂ := (hS (reverseForce v) q).mp hw (reverseForce v') q' hw'
    rw [alternating_reverse_right, reverseForce_twice] at h₂
    linarith
  · intro h
    let r₁ : R →ₗ[ℝ] Port P := (LinearMap.fst ℝ _ _).comp R.subtype
    let r₂ : R →ₗ[ℝ] Port V := (LinearMap.snd ℝ _ _).comp R.subtype
    let s₁ : S →ₗ[ℝ] Port V := (LinearMap.fst ℝ _ _).comp S.subtype
    let s₂ : S →ₗ[ℝ] Port Q := (LinearMap.snd ℝ _ _).comp S.subtype
    let δ : R × S →ₗ[ℝ] Port V := r₂.coprod (-(reverseLinear.comp s₁))
    let g : R × S →ₗ[ℝ] ℝ :=
      ((-(alternatingLinear p)).comp r₁).coprod ((-(alternatingLinear q)).comp s₂)
    have hker : δ.ker ≤ g.ker := by
      rintro ⟨r,s⟩ hrs
      have he : r₂ r = reverseForce (s₁ s) := by
        apply sub_eq_zero.mp
        simpa [δ, sub_eq_add_neg] using LinearMap.mem_ker.mp hrs
      have hm : reverseForce (r₂ r) = s₁ s := by
        rw [he, reverseForce_twice]
      have hh := h (r₁ r) (s₂ s) ⟨r₂ r, r.property, by rw [hm]; exact s.property⟩
      apply LinearMap.mem_ker.mpr
      change -alternating p (r₁ r) + -alternating q (s₂ s) = 0
      linarith
    let f := (δ.rangeRestrict.liftOfSurjective (fun ⟨_, y, hy⟩ => ⟨y, Subtype.ext hy⟩))
      ⟨g, by simpa using hker⟩
    obtain ⟨G, hG⟩ := LinearMap.exists_extend f
    obtain ⟨v, hv⟩ := exists_alternatingLinear G
    have he (x : R × S) : alternating v (δ x) = g x := by
      rw [← alternatingLinear_apply, hv]
      have hh := LinearMap.congr_fun hG (δ.rangeRestrict x)
      change G (δ x) = f (δ.rangeRestrict x) at hh
      rw [hh]
      exact LinearMap.equivOfSurjective_apply _ _
    refine ⟨v, (hR p v).mpr ?_, (hS (reverseForce v) q).mpr ?_⟩
    · intro p' v' h'
      have hh := he (⟨(p',v'), h'⟩, 0)
      change alternating v (v' + -(reverseForce (0,0))) =
        -alternating p p' + -alternating q (0,0) at hh
      simp [reverseForce, alternating] at hh ⊢
      linarith
    · intro v' q' h'
      have hh := he (0, ⟨(v',q'), h'⟩)
      change alternating v (0 + -(reverseForce v')) =
        -alternating p (0,0) + -alternating q q' at hh
      rw [zero_add, ← alternatingLinear_apply, map_neg, alternatingLinear_apply,
        alternating_reverse_right] at hh
      simp [alternating] at hh ⊢
      linarith

/-- The exposed force graph, ordered in the two physical ports. -/
def exposedGraph (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P) (C : V →ₗ[ℝ] V) :
    Submodule ℝ (Port P × Port V) :=
  let force := (A.coprod B).prod ((LinearMap.adjoint B).coprod C)
  LinearMap.range (((LinearMap.fst ℝ P V).prod ((LinearMap.fst ℝ P V).comp force)).prod
    ((LinearMap.snd ℝ P V).prod ((LinearMap.snd ℝ P V).comp force)))

theorem mem_exposedGraph (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P) (C : V →ₗ[ℝ] V)
    (p : Port P) (v : Port V) : (p,v) ∈ exposedGraph A B C ↔ exposed A B C p v := by
  constructor
  · rintro ⟨⟨x,y⟩, h⟩
    change ((x, A x + B y), (y, LinearMap.adjoint B x + C y)) = (p,v) at h
    obtain ⟨⟨hp₁,hp₂⟩, ⟨hv₁,hv₂⟩⟩ := (Prod.mk.inj h).imp Prod.mk.inj Prod.mk.inj
    unfold exposed
    rw [← hp₁, ← hv₁]
    exact ⟨by simpa [add_comm] using hp₂, hv₂⟩
  · rintro ⟨hp,hv⟩
    exact ⟨(p.1,v.1), Prod.ext (Prod.ext rfl (by simpa [add_comm] using hp))
      (Prod.ext rfl hv)⟩

theorem exposed_isLagrangian (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P) (C : V →ₗ[ℝ] V)
    (hA : ∀ x y, ⟪x,A y⟫ = ⟪A x,y⟫) (hC : ∀ x y, ⟪x,C y⟫ = ⟪C x,y⟫) :
    IsLagrangian (exposed A B C) := by
  intro p v
  have identity (x : P) (y : V) :
      alternating p (x,B y + A x) +
        alternating v (y,LinearMap.adjoint B x + C y) =
      ⟪B v.1 + A p.1 - p.2,x⟫ + ⟪LinearMap.adjoint B p.1 + C v.1 - v.2,y⟫ := by
    simp only [alternating, inner_add_right, inner_add_left, inner_sub_left]
    rw [hA, hC, ← LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
    ring
  constructor
  · rintro ⟨hp,hv⟩ ⟨x,f⟩ ⟨y,g⟩ ⟨hf,hg⟩
    change B y + A x = f at hf
    change LinearMap.adjoint B x + C y = g at hg
    rw [← hf, ← hg, identity, hp, hv, sub_self, sub_self, inner_zero_left, inner_zero_left, add_zero]
  · intro h
    let a := B v.1 + A p.1 - p.2
    let b := LinearMap.adjoint B p.1 + C v.1 - v.2
    have ha := h (a,B 0 + A a) (0,LinearMap.adjoint B a + C 0) ⟨rfl,rfl⟩
    have hb := h (0,B b + A 0) (b,LinearMap.adjoint B 0 + C b) ⟨rfl,rfl⟩
    rw [identity] at ha hb
    change ⟪a,a⟫ + ⟪b,0⟫ = 0 at ha
    change ⟪a,0⟫ + ⟪b,b⟫ = 0 at hb
    exact ⟨sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp (by simpa using ha)),
      sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp (by simpa using hb))⟩

theorem shared_isLagrangian (A : P →ₗ[ℝ] P) (D : Q →ₗ[ℝ] Q)
    (B : V →ₗ[ℝ] P) (E : V →ₗ[ℝ] Q) (C F : V →ₗ[ℝ] V)
    (hA : ∀ x y, ⟪x,A y⟫ = ⟪A x,y⟫) (hD : ∀ x y, ⟪x,D y⟫ = ⟪D x,y⟫)
    (hC : ∀ x y, ⟪x,C y⟫ = ⟪C x,y⟫) (hF : ∀ x y, ⟪x,F y⟫ = ⟪F x,y⟫) :
    IsLagrangian (fun p q =>
      (Schur.system (Schur.externalBlocks A D) (Schur.interfaceBlocks B E) (C+F)).Attains
        (WithLp.toLp 2 (p.1,q.1)) (WithLp.toLp 2 (p.2,q.2))) := by
  let flip := LinearEquiv.prodComm ℝ (Port Q) (Port V)
  let S := (exposedGraph D E F).comap flip.symm.toLinearMap
  have hS (v : Port V) (q : Port Q) : (v,q) ∈ S ↔ exposed D E F q v :=
    mem_exposedGraph D E F q v
  have hL := glue_isLagrangian (exposedGraph A B C) S
    (by simpa only [mem_exposedGraph] using exposed_isLagrangian A B C hA hC)
    (by
      intro v q
      simp only [hS]
      rw [exposed_isLagrangian D E F hD hF q v]
      constructor <;> intro h x y he <;> simpa [add_comm] using h y x he)
  intro p q
  unfold IsLagrangian at hL
  simp only [glue, mem_exposedGraph, hS] at hL
  have hbridge (x : Port P) (y : Port Q) :
      (∃ v, exposed A B C x v ∧ exposed D E F y (reverseForce v)) ↔
        (Schur.system (Schur.externalBlocks A D) (Schur.interfaceBlocks B E) (C+F)).Attains
          (WithLp.toLp 2 (x.1,y.1)) (WithLp.toLp 2 (x.2,y.2)) :=
    glue_exposed_iff A D B E C F x y
  simpa only [hbridge] using hL p q

/-- A staged candidate that solves the joint equations is the joint
minimum-norm lift precisely when it is orthogonal to the joint kernel.
The premise can be supplied by a staged lift comparison. -/
theorem joint_selection_iff (B : V →ₗ[ℝ] P) (C : V →ₗ[ℝ] V) (p : P) (u : V)
    (hu : C u = -LinearMap.adjoint B p) :
    u = Schur.singularExtension B C p ↔ u ∈ C.kerᗮ := by
  let v := Schur.singularExtension B C p
  have hv : v ∈ C.kerᗮ :=
    (reconstructLinear C (-LinearMap.adjoint B p)).property
  constructor
  · rintro rfl
    exact hv
  · intro h
    have hk := (Schur.singular_lift_fibre B C p ⟨u,hu⟩ u).mp hu
    have ho : u-v ∈ C.kerᗮ := C.kerᗮ.sub_mem h hv
    have hz := (C.ker.mem_orthogonal _).mp ho (u-v) hk
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hz)

/-- Coupling through a zero internal block imposes a compatibility
condition and leaves a free reaction force. -/
theorem singular_glue (p q f g : ℝ) :
    glue (exposed 0 (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 0)
      (swap (exposed 0 (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 0)) (p,f) (q,g) ↔
      p + q = 0 ∧ f = g := by
  rw [glue_exposed_iff, Schur.shared_attains]
  simp

theorem incompatible_glue :
    ¬ glue (exposed 0 (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 0)
      (swap (exposed 0 (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 0)) (1,0) (1,0) := by
  rw [singular_glue]
  norm_num

end

end Incidence.Linearized.OperatorRelation
