module

import Mathlib.RingTheory.Jacobson.Ideal
public import CRT.Representations.Summands.Residue

/-! # Locality inside the commutant and the actual Jacobson quotient -/

@[expose] public section
noncomputable section
namespace Incidence.Summands
open LinearMap Module
variable {I : Type} {W X Y : Rep I}

def commutant (W : Rep I) : Subalgebra ℂ (End ℂ W.V) where
  carrier := Hom W W
  add_mem' := (Hom W W).add_mem
  zero_mem' := (Hom W W).zero_mem
  one_mem' := one_map W
  mul_mem' := fun a b => chain a b
  algebraMap_mem' c := (Hom W W).smul_mem c (one_map W)

def residue (h : Indecomp W) : commutant W →+* ℂ where
  toFun x := res W x.val
  map_zero' := map_zero (res W)
  map_one' := res_one h
  map_add' _ _ := map_add (res W) _ _
  map_mul' x y := res_mul h x.property y.property

theorem residue_onto (h : Indecomp W) : Function.Surjective (residue h) := by
  intro c
  refine ⟨c • 1,?_⟩
  change res W (c • 1) = c
  rw [map_smul,res_one h,smul_eq_mul,mul_one]

theorem unit_test (h : Indecomp W) (x : commutant W) : IsUnit x ↔ residue h x ≠ 0 := by
  constructor
  · intro u
    exact (u.map (residue h)).ne_zero
  · intro n
    have a : IsUnit x.val := by
      by_contra z
      exact n (singular h x.property z)
    obtain ⟨g,m,e⟩ := inverse_map x.property a
    refine isUnit_iff_exists.mpr ⟨⟨g,m⟩,Subtype.ext ?_,Subtype.ext (LinearMap.ext e)⟩
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := injective_iff_surjective.mp
      (ker_eq_bot.mp ((isUnit_iff_ker_eq_bot _).mp a)) v
    exact congrArg x.val (e w)

theorem local_ring (h : Indecomp W) : IsLocalRing (commutant W) := by
  have : Nontrivial (commutant W) := (residue_onto h).nontrivial
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  rw [unit_test h,unit_test h]
  by_cases z : residue h a = 0
  · right; simp [z]
  · exact .inl z

theorem jacobson (h : Indecomp W) : Ring.jacobson (commutant W) = RingHom.ker (residue h) := by
  ext x
  rw [← Ideal.jacobson_bot,Ideal.mem_jacobson_iff,RingHom.mem_ker]
  constructor
  · intro e
    by_contra n
    obtain ⟨y,_,l⟩ := isUnit_iff_exists.mp ((unit_test h x).mpr n)
    obtain ⟨z,t⟩ := e (-y)
    replace t := congrArg (residue h) (Ideal.mem_bot.mp t)
    replace l := congrArg (residue h) l
    simp only [map_mul,map_one] at l
    simp only [map_mul,map_add,map_neg,map_sub,map_one,map_zero,mul_assoc,neg_mul,l,
      mul_neg,mul_one,neg_add_cancel,zero_sub,neg_eq_zero] at t
    exact one_ne_zero t
  · intro z y
    have a : IsUnit (y * x + 1) := (unit_test h _).mpr (by simp [z])
    obtain ⟨r,_,e⟩ := isUnit_iff_exists.mp a
    rw [mul_add,mul_one,← mul_assoc] at e
    exact ⟨r,Ideal.mem_bot.mpr (sub_eq_zero.mpr e)⟩

def scalarQuotient (h : Indecomp W) :
    (commutant W ⧸ Ring.jacobson (commutant W)) ≃+* ℂ :=
  (Ideal.quotEquivOfEq (jacobson h)).trans
    (RingHom.quotientKerEquivOfSurjective (residue_onto h))

theorem categorical (h : Indecomp W) (f : Hom W X) :
    f ∈ ker (pairing W X) ↔ ∀ g : Hom X W,
      IsUnit (1 - (⟨_,chain g.property f.property⟩ : commutant W)) := by
  constructor
  · intro a g
    rw [mem_ker] at a
    have z := DFunLike.congr_fun a g
    rw [unit_test h,map_sub,map_one]
    change 1 - res W (g.val.comp f.val) ≠ 0
    change res W (g.val.comp f.val) = 0 at z
    simp [z]
  · intro a
    apply (radical h f).mpr
    rintro ⟨g,m,e⟩
    have b := (unit_test h _).mp (a ⟨g,m⟩)
    have z : (⟨_,chain m f.property⟩ : commutant W) = 1 :=
      Subtype.ext (LinearMap.ext e)
    exact b (by rw [z,sub_self,map_zero])

end Incidence.Summands
