module

public import CRT.Algebraic.Deformation.Lifting.AffineElimination

@[expose] public section

namespace Incidence.Linearized.Schur

open scoped RealInnerProductSpace

noncomputable section

variable {V X : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

namespace Elimination
variable {Z I D E : Type*} {F : Z → Prop} {Q : Z → ℝ} {G : I → Prop} {R : I → ℝ}
  {A : D → Prop} {B : D → ℝ} {P : E → Prop} {T : E → ℝ}

def identity (F : Z → Prop) (Q : Z → ℝ) : Elimination F Q F Q where
  project := id
  lift := id
  domain i := by simp
  optimal i hi := ⟨⟨hi,rfl⟩,fun z hz => le_of_eq (congrArg Q hz.2.symm)⟩
  price _ _ := rfl

@[simp] theorem identity_comp (e : Elimination F Q G R) : (identity F Q).comp e = e := rfl
@[simp] theorem comp_identity (e : Elimination F Q G R) : e.comp (identity G R) = e := rfl

theorem assoc (e : Elimination F Q G R) (f : Elimination G R A B) (g : Elimination A B P T) :
    (e.comp f).comp g = e.comp (f.comp g) := rfl

/-- No comparison of arbitrary off-domain lifts is needed. Even in a
tie the transported prices coincide. -/
theorem same_price (e : Elimination F Q G R) {R' : I → ℝ} (f : Elimination F Q G R')
    (he : e.project = f.project) {i : I} (hi : G i) : R i = R' i := by
  have a := e.optimal i hi
  have b := f.optimal i hi
  rw [he] at a
  rw [e.price _ hi,f.price _ hi]
  exact le_antisymm (a.2 _ b.1) (b.2 _ a.1)

theorem same_lift (e : Elimination F Q G R) {R' : I → ℝ} (f : Elimination F Q G R')
    (he : e.project = f.project) {i : I} (hi : G i)
    (hu : ∃! z, OptimalOn (fun x => F x ∧ e.project x = i) Q z) : e.lift i = f.lift i := by
  apply hu.unique (e.optimal i hi)
  rw [he]
  exact f.optimal i hi

end Elimination

/-- A nonempty affine set is represented by a point and a direction space. -/
def translate (x : X) (S : Submodule ℝ X) (y : X) : Prop := y-x ∈ S

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] in
theorem projected_domain (π : X →ₗ[ℝ] V) (x : X) (S : Submodule ℝ X) (v : V) :
    (∃ y, translate x S y ∧ π y = v) ↔ translate (π x) (S.map π) v := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y-x,hy,map_sub π y x⟩
  · rintro ⟨u,hu,he⟩
    exact ⟨u+x,by simpa [translate] using hu,by rw [map_add,he,sub_add_cancel]⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] in
/-- An ambient linear section need only split the projection on the
feasible directions. Its values elsewhere have no role. -/
theorem section_exists (π : X →ₗ[ℝ] V) (S : Submodule ℝ X) :
    ∃ L : V →ₗ[ℝ] X, ∀ v ∈ S.map π, L v ∈ S ∧ π (L v) = v := by
  let f := π.comp S.subtype
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨L,hL⟩ := LinearMap.exists_extend (S.subtype.comp s)
  refine ⟨L,fun v hv => ?_⟩
  obtain ⟨u,hu,rfl⟩ := hv
  let w := f.rangeRestrict ⟨u,hu⟩
  have h : L (π u) = (s w).val := LinearMap.congr_fun hL w
  rw [h]
  exact ⟨(s w).property,congrArg Subtype.val (LinearMap.congr_fun hs w)⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] in
theorem fibre_section (π : X →ₗ[ℝ] V) (x : X) (S : Submodule ℝ X) (L : V →ₗ[ℝ] X)
    (hL : ∀ v ∈ S.map π, L v ∈ S ∧ π (L v) = v)
    (v : V) (hv : ∃ y, translate x S y ∧ π y = v) (y : X) :
    (translate x S y ∧ π y = v) ↔
      ∃ u : ↥(S ⊓ π.ker), y = x-L (π x) + L v + u.val := by
  obtain ⟨hm,he⟩ := hL (v-π x) ((projected_domain π x S v).mp hv)
  constructor
  · rintro ⟨hy,hπ⟩
    refine ⟨⟨y-x-L (v-π x),S.sub_mem hy hm,LinearMap.mem_ker.mpr ?_⟩,?_⟩
    · rw [map_sub,map_sub,hπ,he,sub_self]
    · dsimp; rw [map_sub]; abel
  · rintro ⟨u,rfl⟩
    have eq : x-L (π x)+L v+u.val = x+L (v-π x)+u.val := by rw [map_sub]; abel
    rw [eq]
    constructor
    · unfold translate
      rw [add_assoc,add_sub_cancel_left]
      exact S.add_mem hm u.property.1
    · rw [map_add,map_add,he,show π u.val = 0 from u.property.2,add_zero,add_sub_cancel]

omit [FiniteDimensional ℝ V] in
/-- The affine equations can be expressed as one linear fibre. This
supplies uniqueness without choosing a section of the projection. -/
theorem fibre_unique (π : X →ₗ[ℝ] V) (x : X) (S : Submodule ℝ X)
    (H : X →ₗ[ℝ] X) (hs : H.IsSymmetric)
    (hp : ∀ y ∈ S ⊓ π.ker, y ≠ 0 → 0 < ⟪y,H y⟫) (g : X) (d : ℝ)
    (v : V) (hv : translate (π x) (S.map π) v) :
    ∃! y, OptimalOn (fun z => translate x S z ∧ π z = v) (quadraticAffine H g d) y := by
  let f := S.mkQ.prod π
  have he : (fun z => translate x S z ∧ π z = v) = (fun z => f z = (S.mkQ x,v)) := by
    funext z
    change (z-x ∈ S ∧ π z = v) = ((S.mkQ z,π z) = (S.mkQ x,v))
    rw [Prod.mk.injEq,← sub_eq_zero (a := S.mkQ z) (b := S.mkQ x),← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]
  obtain ⟨y,hy⟩ := (projected_domain π x S v).mpr hv
  rw [he]
  have hy' : f y = (S.mkQ x,v) := by change (fun z => f z = (S.mkQ x,v)) y; rw [← he]; exact hy
  apply equation_minimum f _ ⟨y,hy'⟩ H hs _ g d
  simpa [f,LinearMap.ker_prod] using hp

omit [FiniteDimensional ℝ V] in
theorem private_positive (π : X →ₗ[ℝ] V) (S : Submodule ℝ X)
    (H : X →ₗ[ℝ] X) (hp : ∀ y ∈ S ⊓ π.ker, y ≠ 0 → 0 < ⟪y,H y⟫) :
    ∀ u ≠ 0, 0 < ⟪u,compression H (S ⊓ π.ker).subtype u⟫ := by
  intro u hu
  rw [compression,LinearMap.comp_apply,LinearMap.adjoint_inner_right]
  exact hp _ u.property (fun h => hu (Subtype.ext h))

/-- Curvature is needed only on feasible directions. Evaluate the
homogeneous objective at its conditional minimizer in that direction. -/
theorem projected_positive (π : X →ₗ[ℝ] V) (S : Submodule ℝ X)
    (H : X →ₗ[ℝ] X) (hs : H.IsSymmetric)
    (hp : ∀ y ∈ S, y ≠ 0 → 0 < ⟪y,H y⟫) (L : V →ₗ[ℝ] X)
    (hL : ∀ v ∈ S.map π, L v ∈ S ∧ π (L v) = v)
    (hc : ∀ u ≠ 0, 0 < ⟪u,compression H (S ⊓ π.ker).subtype u⟫) :
    let J := (S ⊓ π.ker).subtype
    let B := (LinearMap.adjoint J).comp (H.comp L)
    let C := positiveBlockEquiv (compression H J) hc
    ∀ v ∈ S.map π, v ≠ 0 → 0 < ⟪v,reducedMetric (compression H L) B C v⟫ := by
  intro J B C v hv hn
  let u := conditionalState C B 0 v
  obtain ⟨hm,he⟩ := hL v hv
  have hπ : π (L v + J u) = v := by
    rw [map_add,he,show π (J u) = 0 from u.property.2,add_zero]
  have hpos := hp _ (S.add_mem hm u.property.1)
    (fun h => hn (hπ.symm.trans ((congrArg π h).trans (map_zero π))))
  have hq := pullback_quadratic H hs 0 0 0 L J hc v u
  simp only [map_zero,zero_add,add_zero] at hq
  rw [coupledQuadratic_complete_square _ B C (compression_symmetric H hs J)] at hq
  simp [u,quadraticAffine,reducedLinear] at hq
  rw [map_add] at hpos
  exact hq ▸ hpos

/-- The projected problem is again a positive affine quadratic problem
on its feasible direction space. The construction can thus be iterated. -/
theorem project_affine (π : X →ₗ[ℝ] V) (x : X) (S : Submodule ℝ X)
    (H : X →ₗ[ℝ] X) (hs : H.IsSymmetric)
    (hp : ∀ y ∈ S, y ≠ 0 → 0 < ⟪y,H y⟫) (g : X) (d : ℝ) :
    ∃ (A : V →ₗ[ℝ] V) (b : V) (c : ℝ), A.IsSymmetric ∧
      (∀ v ∈ S.map π, v ≠ 0 → 0 < ⟪v,A v⟫) ∧
      ∃ e : Elimination (translate x S) (quadraticAffine H g d)
        (translate (π x) (S.map π)) (quadraticAffine A b c), e.project = π := by
  obtain ⟨L,hL⟩ := section_exists π S
  let J := (S ⊓ π.ker).subtype
  have hc := private_positive π S H (fun y hy => hp y hy.1)
  let e := affineElimination (translate x S) π H hs g (x-L (π x)) d L J hc
    (fibre_section π x S L hL)
  let B := (LinearMap.adjoint J).comp (H.comp L)
  let C := positiveBlockEquiv (compression H J) hc
  let b := LinearMap.adjoint J (H (x-L (π x))+g)
  refine ⟨reducedMetric (compression H L) B C,
    reducedLinear (LinearMap.adjoint L (H (x-L (π x))+g)) B C b,
    quadraticAffine H g d (x-L (π x))-⟪b,C.symm b⟫,
    reducedMetric_symmetric _ _ _ (compression_symmetric H hs L) (compression_symmetric H hs J),
    projected_positive π S H hs hp L hL hc,?_⟩
  refine ⟨?_,?_⟩
  exact {
    project := π
    lift := e.lift
    domain := fun v => (projected_domain π x S v).symm
    optimal := fun v hv => e.optimal v ((projected_domain π x S v).mpr hv)
    price := fun v hv => e.price v ((projected_domain π x S v).mpr hv)
  }

  rfl

open scoped ENNReal

/-- On each feasible port the infimum over actual lifts is attained.
The nonnegative encoding clips negative objectives at zero. -/
theorem Elimination.attained_price {Z I : Type*} {F : Z → Prop} {Q : Z → ℝ}
    {G : I → Prop} {R : I → ℝ} (e : Elimination F Q G R) (i : I) (hi : G i) :
    (⨅ z : {z // F z ∧ e.project z = i}, ENNReal.ofReal (Q z.val)) = ENNReal.ofReal (R i) := by
  rw [e.price i hi]
  exact le_antisymm (iInf_le (fun z : {z // F z ∧ e.project z = i} => ENNReal.ofReal (Q z.val)) ⟨_,(e.optimal i hi).1⟩)
    (le_iInf fun z => ENNReal.ofReal_le_ofReal ((e.optimal i hi).2 _ z.property))

open OperatorRelation

variable {P Q : Type*}
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- Charge the seam state once. At attainable ports, the gap to the
composed price is exactly the squared distance to the reconstructed seam. -/
theorem seam_price_gap (A : P →ₗ[ℝ] P) (D : Q →ₗ[ℝ] Q)
    (B : V →ₗ[ℝ] P) (E : V →ₗ[ℝ] Q) (C F : V →ₗ[ℝ] V) (p : Port P) (q : Port Q)
    (h : (system (externalBlocks A D) (interfaceBlocks B E) (C+F)).Attains
      (WithLp.toLp 2 (p.1,q.1)) (WithLp.toLp 2 (p.2,q.2))) :
    let feasible := fun v => (LinearMap.adjoint B p.1+C v)+(LinearMap.adjoint E q.1+F v) = 0 ∧
      B v+A p.1 = p.2 ∧ E v+D q.1 = q.2
    ∃ v, feasible v ∧
      pricedGlue squaredSeam
        (boundaryPrice (fun p w => PLift (exposed A B C p w)) (fun _ _ _ => 0))
        (boundaryPrice (fun w q => PLift (exposed D E F q w)) (fun _ _ _ => 0)) p q =
          ENNReal.ofReal (‖v‖^2) ∧
      ∀ w, feasible w → ‖w‖^2 = ‖v‖^2 + ‖w-v‖^2 := by
  intro feasible
  obtain ⟨x,hx⟩ := (shared_attains A D B E C F p.1 q.1 p.2 q.2).mp h
  let S := ((C+F).prod (B.prod E)).ker
  have mem (w : V) : feasible w ↔ w-x ∈ S := by
    have eq (z : V) : (LinearMap.adjoint B p.1+C z)+(LinearMap.adjoint E q.1+F z) =
        C z+F z+(LinearMap.adjoint B p.1+LinearMap.adjoint E q.1) := by abel
    unfold feasible S
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero,eq,← hx.1, eq x,← hx.2.1,← hx.2.2]
    simp [Prod.ext_iff]
  let v := x-S.starProjection x
  have hv : feasible v := by
    apply (mem v).mpr
    rw [show v-x = -(S.starProjection x) by unfold v; abel]
    exact S.neg_mem (S.starProjection_apply_mem x)
  have hg (w : V) (hw : feasible w) : ‖w‖^2 = ‖v‖^2 + ‖w-v‖^2 := by
    have hwv : w-v ∈ S := by
      rw [← sub_sub_sub_cancel_right w v x]
      exact S.sub_mem ((mem _).mp hw) ((mem _).mp hv)
    have ho := (S.mem_orthogonal _).mp (S.sub_starProjection_mem_orthogonal x) _ hwv
    have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
    change ‖w-v+v‖ * ‖w-v+v‖ = _ at hp
    rw [sub_add_cancel] at hp
    simpa only [pow_two,add_comm] using hp
  refine ⟨v,hv,?_,hg⟩
  rw [pricedGlue_exposed]
  apply le_antisymm (iInf_le (fun w : {w // feasible w} => ENNReal.ofReal (‖w.val‖^2)) ⟨v,hv⟩)
  apply le_iInf
  intro w
  apply ENNReal.ofReal_le_ofReal
  rw [hg w.val w.property]
  exact le_add_of_nonneg_right (sq_nonneg _)

end
end Incidence.Linearized.Schur
