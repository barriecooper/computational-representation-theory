module

public import CRT.Algebraic.Deformation.CorrectionTransport
public import CRT.Algebraic.Deformation.OrbitExtension

/-!
# The missing correction in the tied orbit

On the small pencil the sum of homogeneous kernels is precisely the
hyperplane y = 0. The remaining coordinate of the class is one.
`tied_value` computes this same normalized invariant after staging.
-/

@[expose] public section
noncomputable section
namespace Incidence.Extension
open LinearMap Correction
/-- A surjective scalar test with the exact homogeneous kernel computes
the full quotient, including its normalization. -/
def Sequence.scalarChart {K N E Q : Type} [Field K] [AddCommGroup N] [Module K N]
    [AddCommGroup E] [Module K E] [AddCommGroup Q] [Module K Q]
    (S : Sequence K Bool N E Q) (f : (Q →ₗ[K] N) →ₗ[K] K)
    (h : freedom S.boundary = ker f) (onto : Function.Surjective f) :
    ((Q →ₗ[K] N) ⧸ freedom S.boundary) ≃ₗ[K] K :=
  (Submodule.quotEquivOfEq _ _ h).trans (f.quotKerEquivOfSurjective onto)

namespace Pencil

/-- Present the pencil with the actual kernel of its projection. -/
def model : Sequence ℂ Bool (ker π) Space ℂ where
  inc := (ker π).subtype
  π := π
  mono := (ker π).subtype_injective
  onto q := ⟨q • vector 0 0,by rw [map_smul,unit,smul_eq_mul,mul_one]⟩
  exactness := (Submodule.range_subtype _).symm
  lower i := ((op i).comp (ker π).subtype).codRestrict _ fun _ => kills _ _
  act := pair
  left _ _ := rfl
  right := kills

/-- Every represented pencil element admits its own section. -/
theorem feasible : model.Local := model.local_of_separate separate

/-- Read the y coordinate of the correction at the quotient unit. -/
def sensor : (ℂ →ₗ[ℂ] ker π) →ₗ[ℂ] ℂ where
  toFun h := (h 1).val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem evaluate (h : ℂ →ₗ[ℂ] ker π) (i : Bool) (q : ℂ) :
    model.inc (model.boundary h i q) = op i (h q).val := by
  change ((model.lower i (h q) - h (0 : ℂ)) : ker π).val = _
  rw [map_zero,sub_zero]
  rfl

private theorem homogeneous (h : ℂ →ₗ[ℂ] ker π) (i : Bool) :
    h ∈ (row model.boundary i).ker ↔ op i (h 1).val = 0 := by
  constructor
  · intro e
    change model.boundary h i = 0 at e
    rw [← evaluate,e]; simp
  · intro e
    change model.boundary h i = 0
    apply LinearMap.ext_ring
    apply model.mono
    rw [evaluate,e]; simp

/-- P forces x and y to vanish, Q forces y and z. Every correction
with y zero splits by putting just the z coordinate on the P side. -/
theorem hyperplane : freedom (X := ℂ →ₗ[ℂ] ker π) (K := ℂ) (Y := fun _ => ℂ →ₗ[ℂ] ker π) model.boundary = ker sensor := by
  apply le_antisymm
  · apply sup_le
    · intro h e
      have a := congrFun ((homogeneous h false).mp e) 4
      change (h 1).val 1 + (h 1).val 5 = 0 at a
      have b : (h 1).val 5 = 0 := (h 1).property
      rw [b,add_zero] at a
      exact a
    · intro h e
      exact congrFun ((homogeneous h true).mp e) 3
  · intro h e
    change (h 1).val 1 = 0 at e
    let z : ker π := ⟨![0,0,(h 1).val 2,0,0,0],rfl⟩
    let p := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight z
    have j : p 1 = z := one_smul ℂ z
    refine Submodule.mem_sup.mpr ⟨p,(homogeneous _ _).mpr ?_,h-p,
      (homogeneous _ _).mpr ?_,by abel⟩
    · rw [j]
      ext k
      fin_cases k <;> simp [op,P,z]
    · change op true (h 1 - p 1).val = 0
      rw [j]
      ext k
      fin_cases k <;> try rfl
      · change (h 1).val 1 - 0 = 0
        rw [e,sub_zero]
      · exact sub_self ((h 1).val 2)

/-- The two correcting lifts differ by one unit of y, independent of
the initial section and of both free homogeneous choices. -/
theorem unit_difference {x y : ℂ →ₗ[ℂ] ker π}
    (hx : model.boundary x false = model.error model.lift false)
    (hy : model.boundary y true = model.error model.lift true) :
    sensor (x-y) = 1 := by
  have p := evaluate x false 1
  have q := evaluate y true 1
  rw [hx,model.factor model.lift_eq] at p
  rw [hy,model.factor model.lift_eq] at q
  change P (model.lift 1) - model.lift 0 = P (x 1).val at p
  change Q (model.lift 1) - model.lift 0 = Q (y 1).val at q
  rw [map_zero,sub_zero] at p q
  have b : (x 1).val 5 = 0 := (x 1).property
  have f := congrFun p 4
  change (model.lift 1) 1 + (model.lift 1) 5 = (x 1).val 1 + (x 1).val 5 at f
  have g : (model.lift 1) 1 = (y 1).val 1 := congrFun q 3
  have j : (model.lift 1) 5 = 1 := model.lift_eq 1
  change (x 1).val 1 - (y 1).val 1 = 1
  rw [b,add_zero,g,j] at f
  rw [← f,add_sub_cancel_left]

/-- Arbitrary y coordinates are possible before imposing the rows. -/
theorem sensor_onto : Function.Surjective sensor := by
  intro t
  let z : ker π := ⟨![0,t,0,0,0,0],rfl⟩
  refine ⟨(LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight z,?_⟩
  change (↑((1 : ℂ) • z) : Space) 1 = t
  rw [one_smul]
  rfl

/-- Identifies the entire pencil discrepancy space with one scalar. -/
def coordinate := model.scalarChart sensor hyperplane sensor_onto

/-- The obstruction generates the one-dimensional discrepancy space. -/
theorem value : coordinate (model.location feasible) = 1 := by
  obtain ⟨x,hx⟩ := (model.feasible_iff model.lift_eq false).mpr (feasible false)
  obtain ⟨y,hy⟩ := (model.feasible_iff model.lift_eq true).mpr (feasible true)
  rw [model.location_eq feasible model.lift_eq (x := x) (y := y) hx hy]
  exact unit_difference hx hy

end Pencil

namespace Orbit
open Gluing

/-- Even the stronger, algebra-wise test holds for the tied diagram. -/
theorem tied_local : (staged tied).Local := (staged tied).local_of_separate individually

/-- Transport back to the pencil for the normalized missing coordinate. -/
def tiedCoordinate :=
  ((staged tied).changeGap Pencil.model comparison.symm).trans Pencil.coordinate

/-- The actual tied class evaluates to one under the transported isomorphism. -/
theorem tied_value : tiedCoordinate ((staged tied).location tied_local) = 1 := by
  exact (congrArg Pencil.coordinate ((staged tied).natural_location Pencil.model
    comparison.symm tied_local Pencil.feasible)).trans Pencil.value

/-- The tied kernels cannot span, as predicted by the original joint test. -/
theorem tied_proper : freedom (staged tied).boundary < ⊤ :=
  lt_of_le_of_ne le_top fun h => jointly ((staged tied).vanishes.mpr
    ((staged tied).glue tied_local h))

/-- Restoring the residual equations preserves the nonzero class itself. -/
theorem restored_class :
    (staged restored).changeGap (staged tied) eliminateBridge
      ((staged restored).location ((staged restored).local_of_separate prediction.1)) =
      (staged tied).location tied_local :=
  Sequence.natural_location _ _ _ _ _

/-- For free gains the prescribed class is zero. This does not require
a spanning assertion about arbitrary discrepancies. -/
theorem free_zero : ∃ h : (staged unrestricted).Local, (staged unrestricted).location h = 0 := by
  have c := (staged unrestricted).vanishes.mp free_split
  exact ⟨(staged unrestricted).local_of_separate c.separate,
    ((staged unrestricted).location_zero _).mpr c⟩

end Orbit
end Incidence.Extension
