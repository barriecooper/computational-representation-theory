module

public import CRT.Boolean.Quadratic.CubicOrbit
public import CRT.Boolean.Quadratic.PairCost

/-! # Polar overlap on a prescribed slice

`overlap` identifies the common polar image with directions surviving
one turn. This needs no polynomial identity. Start with `count` for
the price of a slice whose annihilator spans in one or two turns.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs
open Module Submodule Orbit
variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {f h : V → F} {a : Quad f} {b : Quad h}
  {J : Dual F V →ₗ[F] Dual F V} {U : Submodule F V}

/-- Two nonsingular polar maps with a specified relative action on rows.
No assumption on the order of this action. -/
structure PolarTurn (a : Quad f) (b : Quad h) (J : Dual F V →ₗ[F] Dual F V) : Prop where
  /-- The first form identifies inputs with covectors. -/
  first : Function.Injective (form a)
  /-- The second image also preserves dimensions. -/
  second : Function.Injective (form b)
  /-- Turn the first image into the second pointwise. -/
  link : ∀ x, J (form a x) = form b x

namespace PolarTurn

/-- Directions killed by the annihilator and its first turn. -/
def survivors (J : Dual F V →ₗ[F] Dual F V) (U : Submodule F V) :=
  (hull J U.dualAnnihilator).dualCoannihilator

variable (p : PolarTurn a b J)
include p

/-- Injectivity of the first form supplies every test covector. -/
theorem onto : Function.Surjective (form a) := by
  apply LinearMap.range_eq_top.mp
  apply eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj p.first]
  simp

/-- Symmetry turns a polar coincidence into the transpose relation
between the corresponding input vectors. -/
theorem swap {x y : V} (e : form a x = form b y) (l : Dual F V) : J l y = l x := by
  obtain ⟨z,rfl⟩ := p.onto l
  rw [p.link]
  change pol h z y = pol f z x
  rw [symm_pol h,symm_pol f]
  exact (DFunLike.congr_fun e z).symm

omit p [FiniteDimensional F V] in
/-- A surviving direction lies in the original slice direction space. -/
theorem inside : survivors J U ≤ U := by
  intro x hx
  have t : x ∈ U.dualAnnihilator.dualCoannihilator :=
    (mem_dualCoannihilator _).mpr fun l m =>
      (mem_dualCoannihilator _).mp hx l (mem_sup_left m)
  simpa using t

/-- The second image of the survivors is precisely the overlap of the
two images of U. Thus its dimension is the deficiency of the first hull. -/
theorem overlap (U : Submodule F V) :
    (survivors J U).map (form b) = U.map (form a) ⊓ U.map (form b) := by
  apply le_antisymm
  · rintro _ ⟨y,m,rfl⟩
    obtain ⟨x,e⟩ := p.onto (form b y)
    refine ⟨⟨x,?_,e⟩,⟨y,inside m,rfl⟩⟩
    have t : x ∈ U.dualAnnihilator.dualCoannihilator := by
      refine (mem_dualCoannihilator _).mpr fun l k => ?_
      rw [← p.swap e]
      exact (mem_dualCoannihilator _).mp m _ (mem_sup_right (mem_map_of_mem k))
    simpa using t
  rintro _ ⟨⟨x,i,rfl⟩,y,j,e⟩
  refine ⟨y,(mem_dualCoannihilator _).mpr ?_,e⟩
  intro l m
  obtain ⟨v,r,_,⟨w,k,rfl⟩,rfl⟩ := mem_sup.mp m
  rw [LinearMap.add_apply,p.swap e.symm,(mem_dualAnnihilator _).mp r _ j,
    (mem_dualAnnihilator _).mp k _ i,zero_add]

/-- A second turn completing the span excludes every three-term chain
in U. The first image of the survivors misses the entire second image. -/
theorem disjoint (full : Cubic.closure J U.dualAnnihilator = ⊤) :
    (survivors J U).map (form a) ⊓ U.map (form b) = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨⟨x,i,rfl⟩,y,j,e⟩
  have zero (l : Dual F V) : l y = 0 := by
    have m : l ∈ Cubic.closure J U.dualAnnihilator := by rw [full]; trivial
    obtain ⟨_,r,_,⟨v,k,rfl⟩,rfl⟩ := mem_sup.mp m
    obtain ⟨a',t,_,⟨w,q,rfl⟩,rfl⟩ := mem_sup.mp r
    have z := (mem_dualCoannihilator _).mp i
    rw [LinearMap.add_apply,LinearMap.add_apply,p.swap e.symm,p.swap e.symm,
      (mem_dualAnnihilator _).mp t _ j,z w (mem_sup_left q),z v (mem_sup_right k),
      zero_add,zero_add]
  have hy := (Module.forall_dual_apply_eq_zero_iff F y).mp zero
  rw [← e,hy,map_zero]
  exact zero_mem _

/-- Count first in the annihilator. The overlap term vanishes if the
first hull is full, giving three units of dimension per direction. -/
theorem count (i : U.map (form a) ≤ U.dualAnnihilator)
    (j : U.map (form b) ≤ U.dualAnnihilator) :
    3 * finrank F U ≤ finrank F V + finrank F (survivors J U) := by
  have s := finrank_sup_add_finrank_inf_eq (U.map (form a)) (U.map (form b))
  rw [← p.overlap] at s
  have := finrank_mono (sup_le i j)
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have := (equivMapOfInjective (form a) p.first U).finrank_eq
  have := (equivMapOfInjective (form b) p.second U).finrank_eq
  have := (equivMapOfInjective (form b) p.second (survivors J U)).finrank_eq
  omega

/-- With at most two turns needed, at most half the slice survives.
Together with `count` this gives 5 dim U ≤ 2 dim V. -/
theorem half (full : Cubic.closure J U.dualAnnihilator = ⊤) :
    2 * finrank F (survivors J U) ≤ finrank F U := by
  let E := survivors J U
  have d : E.map (form a) ⊓ E.map (form b) = ⊥ := by
    apply eq_bot_iff.mpr
    exact (inf_le_inf_left _ (map_mono inside)).trans (p.disjoint full).le
  have s := finrank_sup_add_finrank_inf_eq (E.map (form a)) (E.map (form b))
  rw [d,finrank_bot] at s
  have sub : E.map (form b) ≤ U.map (form a) := (p.overlap U).le.trans inf_le_left
  have := finrank_mono (sup_le (map_mono (show E ≤ U from inside)) sub)
  have := (equivMapOfInjective (form a) p.first U).finrank_eq
  have := (equivMapOfInjective (form a) p.first E).finrank_eq
  have := (equivMapOfInjective (form b) p.second E).finrank_eq
  change 2 * finrank F E ≤ _
  omega

end PolarTurn
end Incidence.BooleanQuadratic.Pairs
