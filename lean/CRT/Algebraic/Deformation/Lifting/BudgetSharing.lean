module

public import CRT.Algebraic.Deformation.Lifting.BudgetThreshold

/-! # Which ties preserve all positive budgets? -/

@[expose] public section
noncomputable section
namespace Incidence.Budget
open LinearMap Linearized Relative Filter
open scoped Topology InnerProductSpace
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]


variable (D : X →ₗ[ℝ] Y) (S : Submodule ℝ X)

omit [FiniteDimensional ℝ X] in
theorem premium (x u : X) (hx : x ∈ (ker D)ᗮ) (e : D u = D x) :
    ‖u‖ ^ 2 = ‖x‖ ^ 2 + ‖u - x‖ ^ 2 := by
  have h := (Submodule.mem_orthogonal _ _).mp hx (u - x)
    (mem_ker.mpr (by rw [map_sub,e,sub_self]))
  have b := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  rw [sub_add_cancel] at b
  simpa only [pow_two,add_comm] using b

theorem keep (h : (ker D)ᗮ ≤ S) (y : Y) {R : ℝ} (hr : 0 ≤ R) :
    value (D.comp S.subtype) y R = value D y R := by
  apply le_antisymm
  · apply compare _ _ _ _ hr
    intro x
    refine ⟨⟨_,h ((ker D)ᗮ.starProjection_apply_mem x)⟩,
      (ker D)ᗮ.norm_starProjection_apply_le x,?_⟩
    change D ((ker D)ᗮ.starProjection x) = D x
    rw [Submodule.starProjection_orthogonal_val,map_sub,
      mem_ker.mp ((ker D).starProjection_apply_mem x),sub_zero]
  · exact compare _ _ _ _ hr fun u => ⟨u.val,le_rfl,rfl⟩

theorem need (h : ∀ x : X, ∀ R : ℝ, 0 < R →
    value (D.comp S.subtype) (D x) R = value D (D x) R) : (ker D)ᗮ ≤ S := by
  intro x hx
  by_cases e : x = 0
  · exact e.symm ▸ S.zero_mem
  have a := norm_pos_iff.mpr e
  have b := h x ‖x‖ a
  rw [(vanishes _ _ _ a.le).mpr ⟨x,le_rfl,rfl⟩] at b
  obtain ⟨u,hu,eq⟩ := (vanishes _ _ _ a.le).mp b
  have p := premium D x u.val hx eq
  change ‖u.val‖ ≤ ‖x‖ at hu
  have same : u.val = x := sub_eq_zero.mp (norm_le_zero_iff.mp
    (by nlinarith [norm_nonneg u.val]))
  exact same ▸ u.property

abbrev cut (F : X →ₗ[ℝ] Y) (T : Submodule ℝ X) : T →ₗ[ℝ] Y := F.comp T.subtype

abbrev ties (A : X →ₗ[ℝ] Y) (S : Submodule ℝ X) := S.comap (ker A).subtype

variable (A B : X →ₗ[ℝ] Y)

variable [FiniteDimensional ℝ Y]

theorem restrict_curve (base : S.map A = range A) (y : Y) {R : ℝ} (hR : 0 ≤ R) :
    curve (A.comp S.subtype) (B.comp S.subtype) y R =
      value (X := ↥(ties A S)) (cut (velocity A B) (ties A S)) ((range A)ᗮ.starProjection y) R := by
  have e : range (A.comp S.subtype) = range A := by rw [range_comp,Submodule.range_subtype,base]
  unfold curve
  have proj (v : Y) : (range (A.comp S.subtype))ᗮ.starProjection v =
      (range A)ᗮ.starProjection v := congrArg (fun U : Submodule ℝ Y => Uᗮ.starProjection v) e
  rw [proj]
  apply le_antisymm
  · apply compare _ _ _ _ hR
    intro u
    refine ⟨⟨⟨u.val.val,u.property⟩,mem_ker.mpr (mem_ker.mp u.val.property)⟩,le_rfl,?_⟩
    change (range (A.comp S.subtype))ᗮ.starProjection (B u.val.val) =
      (range A)ᗮ.starProjection (B u.val.val)
    rw [proj]
  · apply compare _ _ _ _ hR
    intro u
    refine ⟨⟨⟨u.val.val,mem_ker.mpr (mem_ker.mp u.property)⟩,u.val.property⟩,le_rfl,?_⟩
    change (range A)ᗮ.starProjection (B u.val.val) =
      (range (A.comp S.subtype))ᗮ.starProjection (B u.val.val)
    rw [proj]

theorem prices_iff (base : S.map A = range A) :
    (∀ y : Y, ∀ R : ℝ, 0 < R →
      curve (A.comp S.subtype) (B.comp S.subtype) y R = curve A B y R) ↔
      (ker (velocity A B))ᗮ ≤ ties A S := by
  constructor
  · intro h
    apply need
    intro x R hr
    have e := h (velocity A B x) R hr
    rw [restrict_curve S A B base _ hr.le,curve] at e
    have p : (range A)ᗮ.starProjection (velocity A B x) = velocity A B x :=
      Submodule.starProjection_eq_self_iff.mpr
        ((range A)ᗮ.starProjection_apply_mem (B x.val))
    rw [p] at e
    exact e
  intro h y R hr
  rw [restrict_curve S A B base y hr.le]
  exact keep (velocity A B) (ties A S) h _ hr.le

theorem directions_iff (base : S.map A = range A) :
    range (velocity (A.comp S.subtype) (B.comp S.subtype)) = range (velocity A B) ↔
      ties A S ⊔ ker (velocity A B) = ⊤ := by
  have e : range (A.comp S.subtype) = range A := by rw [range_comp,Submodule.range_subtype,base]
  have proj (v : Y) : (range (A.comp S.subtype))ᗮ.starProjection v =
      (range A)ᗮ.starProjection v := congrArg (fun U : Submodule ℝ Y => Uᗮ.starProjection v) e
  have eq : range (velocity (A.comp S.subtype) (B.comp S.subtype)) =
      (ties A S).map (velocity A B) := by
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨⟨u.val.val,mem_ker.mpr (mem_ker.mp u.property)⟩,u.val.property,
        (proj (B u.val.val)).symm⟩
    rintro ⟨u,hu,rfl⟩
    exact ⟨⟨⟨u.val,hu⟩,mem_ker.mpr (mem_ker.mp u.property)⟩,proj (B u.val)⟩
  rw [eq,Submodule.eq_top_iff']
  constructor
  · intro h x
    exact (lost _ _ x).mp (h.symm ▸ mem_range_self _ x)
  intro h
  exact le_antisymm (image_le _ _) (by rintro _ ⟨x,rfl⟩; exact (lost _ _ x).mpr (h x))

end Incidence.Budget
