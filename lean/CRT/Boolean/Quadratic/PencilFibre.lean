module

public import CRT.Boolean.Quadratic.FibreRows
public import CRT.Boolean.Quadratic.PencilSlice

/-!
# The size of a fibre for an order-three pencil

If the annihilator and its turn span, the two polar images of the
directions are independent together. For a common isotropic fibre
both images also belong to the intersection. Counting there gives
the sharp three-quarter lower bound in terms of input dimension.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs
open Module Submodule Orbit
variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {f h : V → F} {a : Quad f} {b : Quad h}
  {J : Dual F V →ₗ[F] Dual F V} {U : Submodule F V}

namespace Pencil

variable (p : Pencil a b J)
include p

omit [FiniteDimensional F V] in
private theorem first_inj : Function.Injective (form a) := by
  intro x y e
  apply p.faithful
  rw [← p.link,← p.link,e]

/-- The two images cannot meet along a nonzero direction when the
annihilator and its turn jointly span. No isotropy is needed here. -/
theorem separate (full : hull J U.dualAnnihilator = ⊤)
    (x y : U) (e : form a x = form b y) : x = 0 ∧ y = 0 := by
  have onto : Function.Surjective (form a) := by
    apply LinearMap.range_eq_top.mp
    apply eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj p.first_inj]
    simp
  have swap (l : Dual F V) : J l y = l x := by
    obtain ⟨z,rfl⟩ := onto l
    rw [p.link]
    change pol h z y = pol f z x
    rw [symm_pol h,symm_pol f]
    exact (DFunLike.congr_fun e z).symm
  have zero (l : Dual F V) : l y = 0 := by
    have t : l ∈ hull J U.dualAnnihilator := by rw [full]; trivial
    obtain ⟨v,i,_,⟨w,k,rfl⟩,rfl⟩ := mem_sup.mp t
    rw [LinearMap.add_apply,swap,(mem_dualAnnihilator _).mp i _ y.property,
      (mem_dualAnnihilator _).mp k _ x.property,zero_add]
  have hy : (y : V) = 0 := (Module.forall_dual_apply_eq_zero_iff F (y : V)).mp zero
  have hx : (x : V) = 0 := p.first_inj (by rw [e,hy,map_zero,map_zero])
  exact ⟨Subtype.ext hx,Subtype.ext hy⟩

/-- A simultaneous isotropic subspace with spanning annihilator orbits
has at most a quarter of the ambient binary dimension. -/
theorem quarter (full : hull J U.dualAnnihilator = ⊤)
    (i : ∀ x ∈ U, ∀ y ∈ U, pol f x y = 0)
    (j : ∀ x ∈ U, ∀ y ∈ U, pol h x y = 0) :
    4 * finrank F U ≤ finrank F V := by
  let A := U.dualAnnihilator
  let B := U.map (form a)
  let C := U.map (form b)
  have bi (x : V) (m : x ∈ U) : form a x ∈ A := (mem_dualAnnihilator _).mpr (i x m)
  have ci (x : V) (m : x ∈ U) : form b x ∈ A := (mem_dualAnnihilator _).mpr (j x m)
  have sub : B ⊔ C ≤ A ⊓ A.map J := by
    apply sup_le
    · rintro _ ⟨x,m,rfl⟩
      refine ⟨bi x m,mem_map.mpr ⟨_,A.add_mem (bi x m) (ci x m),?_⟩⟩
      rw [← p.link,map_add,p.rotate,add_left_comm,twice,add_zero]
    rintro _ ⟨x,m,rfl⟩
    exact ⟨ci x m,mem_map.mpr ⟨_,bi x m,p.link x⟩⟩
  have dis : B ⊓ C = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨x,m,rfl⟩,y,n,e⟩
    have z := (p.separate full ⟨x,m⟩ ⟨y,n⟩ e.symm).1
    have t : x = 0 := congrArg Subtype.val z
    rw [t,map_zero]
    exact zero_mem _
  have d : finrank F U = finrank F B :=
    (equivMapOfInjective (form a) p.first_inj U).finrank_eq
  have g : finrank F U = finrank F C :=
    (equivMapOfInjective (form b) p.faithful U).finrank_eq
  have k := finrank_sup_add_finrank_inf_eq B C
  rw [dis,finrank_bot] at k
  have m := finrank_sup_add_finrank_inf_eq A (A.map J)
  change A ⊔ A.map J = ⊤ at full
  rw [full,finrank_top] at m
  have eq : finrank F (Dual F V) = finrank F V := by simp
  have size : finrank F U + finrank F A = finrank F V :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have := finrank_mono sub
  have := finrank_map_le J A
  omega

/-- Every chronological realization of an order-three pencil pays
at least three ANDs per four input dimensions, regardless of feedback. -/
theorem price {s : ℕ} (t : Computes false (pair f h) s) :
    3 * finrank F V ≤ 4*s := by
  obtain ⟨S,z,read⟩ := t
  obtain ⟨i,j⟩ := reads.mp read
  obtain ⟨U,x,d,c,full⟩ := prescribed z p.rotate (by
    intro u e
    apply p.faithful
    rw [map_zero]
    exact LinearMap.ext (e h j))
  have iso (v : V → F) (q : Quad v) (k : pol v ∈ S) :
      ∀ y ∈ U, ∀ w ∈ U, pol v y w = 0 := by
    intro y m w n
    rw [← show pol (v ∘ slice U x) ⟨y,m⟩ ⟨w,n⟩ = pol v y w from
      pullback q x U.subtype ⟨y,m⟩ ⟨w,n⟩,c v k]
    rfl
  have := p.quarter full (iso f a i) (iso h b j)
  omega

end Pencil
end Incidence.BooleanQuadratic.Pairs
