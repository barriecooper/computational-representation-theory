module

public import CRT.Representations.Morphisms.TableDual
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dual.Basis

/-! # Sign characters over arbitrary coefficient fields with two nonzero -/

@[expose] public section
noncomputable section
namespace Incidence.Tables.Affine
open Finsupp Module
open scoped Classical
variable {S I J k : Type} [Field k]

abbrev Bit := ZMod 2
variable {H : Type} [AddCommGroup H] [Module Bit H]

def phase (k : Type) [Field k] (b : Bit) : k := if b = 0 then 1 else -1

theorem phase_add (a b : Bit) : phase k (a+b) = phase k a * phase k b := by
  have cases : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
  rcases cases a with rfl|rfl <;> rcases cases b with rfl|rfl <;>
    simp [phase,show (1:Bit)+1 = 0 by decide]

theorem phase_cancel (a : Bit) (x : k) : phase k a * (phase k a * x) = x := by
  unfold phase
  split <;> simp

def signs (k : Type) [Field k] (a : Dual Bit H) (x : H) := phase k (a x)

def character (k : Type) [Field k] (a : Dual Bit H) : Multiplicative H →* k where
  toFun x := signs k a x.toAdd
  map_one' := by simp [signs,phase]
  map_mul' := by simp [signs,phase_add]

theorem distinct (two : (2 : k) ≠ 0) :
    Function.Injective (character (H := H) k) := by
  intro a b e
  apply LinearMap.ext
  intro x
  have h : phase k (a x) = phase k (b x) := DFunLike.congr_fun e (Multiplicative.ofAdd x)
  have n : (1:k) ≠ -1 := fun t => two (by rw [one_add_one_eq_two.symm,← neg_eq_iff_add_eq_zero]; exact t.symm)
  have cases : ∀ y : Bit, y = 0 ∨ y = 1 := by decide
  rcases cases (a x) with p|p <;> rcases cases (b x) with q|q <;>
    simp_all only [phase,one_ne_zero,ite_true,ite_false,Ne.symm n]

theorem independent_signs (two : (2 : k) ≠ 0) :
    LinearIndependent k (signs (H := H) k) :=
  (linearIndependent_monoidHom (Multiplicative H) k).comp _ (distinct two)

def walsh (k : Type) [Field k] : (H →₀ k) →ₗ[k] (Dual Bit H → k) := test (signs k)

variable [Finite H]

theorem walsh_bijective (two : (2 : k) ≠ 0) :
    Function.Bijective (walsh (H := H) k) := by
  let e := (Module.finBasis Bit H).toDualEquiv
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofEquiv H e.toEquiv
  have sur : Function.Surjective (walsh (H := H) k) := by
    intro y
    apply (test_image (signs k) y).mpr
    intro c h
    have z : c = 0 := (independent_signs two) (h.trans (map_zero _).symm)
    rw [z,map_zero]
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr sur,sur⟩
  rw [finrank_finsupp_self,finrank_pi]
  exact Fintype.card_congr e.toEquiv

end Incidence.Tables.Affine
