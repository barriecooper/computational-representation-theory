module

public import CRT.Algebraic.Deformation.Lifting.MinorForms

/-!
# Recovering cubes from products of distinct columns

Two linear relations on a list of forms allow repeated factors to be
eliminated. A systematic family with two extra coordinates supplies
the relations in every length.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Parity
open Module
variable {t : ℕ}

/-- Distinct complex labels for the column positions. -/
def w (i : Fin t) : ℂ := i.val

/-- Distinct labels permit division after one coefficient is eliminated. -/
theorem distinct {i j : Fin t} (h : i ≠ j) : w i - w j ≠ 0 := by
  apply sub_ne_zero.mpr
  unfold w
  exact fun e => h (Fin.ext (Nat.cast_injective (R := ℂ) e))

private theorem isolate {V : Type} [AddCommGroup V] [Module ℂ V]
    (C : Submodule ℂ V) (f : Fin t → V) (i : Fin t) (z : ∑ j, f j = 0)
    (h : ∀ j, j ≠ i → f j ∈ C) : f i ∈ C := by
  have e := Finset.sum_erase_add _ f (Finset.mem_univ i)
  rw [z,add_eq_zero_iff_neg_eq] at e
  rw [← e]
  exact C.neg_mem (C.sum_mem fun j hj => h j (Finset.mem_erase.mp hj).1)

/-- Every pure cube follows from distinct triples under the two checks. -/
theorem cubes (C : Submodule ℂ (Graded.Forms t)) (F : Fin t → Graded.Forms t)
    (z : ∑ i, F i = 0) (p : ∑ i, w i • F i = 0)
    (h : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → F i * F j * F l ∈ C)
    (i : Fin t) : F i ^ 3 ∈ C := by
  have two (j : Fin t) (ne : j ≠ i) : F i * F i * F j ∈ C := by
    have e : ∑ l, (w l - w j) • (F l * F i * F j) = 0 := by
      simp only [← smul_mul_assoc,← Finset.sum_mul,sub_smul,Finset.sum_sub_distrib,
        ← Finset.smul_sum,p,z,smul_zero,sub_zero,zero_mul]
    have m := isolate C _ i e (by
      intro l li
      by_cases lj : l = j
      · subst l; simp
      exact C.smul_mem _ (h l i j li lj ne.symm))
    simpa [inv_smul_smul₀ (distinct ne.symm)] using C.smul_mem (w i - w j)⁻¹ m
  have e : ∑ j, F i * F i * F j = 0 := by rw [← Finset.mul_sum,z,mul_zero]
  rw [pow_succ,sq]
  exact isolate C _ i e two

/-- The two check positions have labels zero and one. -/
structure Checks (t : ℕ) where
  /-- First check position. -/
  o : Fin t
  /-- Second check position. -/
  a : Fin t
  /-- Label zero. -/
  ho : o.val = 0
  /-- Label one. -/
  ha : a.val = 1

namespace Checks
variable (b : Checks t)

/-- Correct a vector by two check entries, cancelling its sum and moment. -/
def encode : (Fin t → ℂ) →ₗ[ℂ] (Fin t → ℂ) where
  toFun u := u - (∑ i, u i) • Pi.single b.o 1 +
    (∑ i, w i * u i) • (Pi.single b.o 1 - Pi.single b.a 1)
  map_add' u v := by
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,add_smul]
    abel
  map_smul' c u := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (w _) c,← Finset.mul_sum,
      RingHom.id_apply,smul_add,smul_sub,smul_smul]

/-- The two check coordinates are different. -/
theorem ne : b.o ≠ b.a := fun e => by have := congrArg Fin.val e; simp [b.ho,b.ha] at this

/-- The first check cancels the unit input. -/
theorem unit : b.encode (Pi.single b.o 1) = 0 := by
  simp [encode,Pi.single_apply,w,b.ho]

/-- The second check also contributes no data. -/
theorem pivot : b.encode (Pi.single b.a 1) = 0 := by
  simp [encode,Pi.single_apply,w,b.ha]

/-- Positions outside the checks are unmodified. -/
theorem data (u) {i} (h : i ≠ b.o) (g : i ≠ b.a) : b.encode u i = u i := by
  simp [encode,h,g]

/-- Encoded column as a linear form. -/
def F (i : Fin t) : Graded.Forms t := fun u => b.encode u i

/-- Sum check on the column forms. -/
theorem sum : ∑ i, b.F i = 0 := by
  funext u
  simp only [Finset.sum_apply,F,encode,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,
    Pi.sub_apply,Pi.smul_apply,Finset.sum_add_distrib,Finset.sum_sub_distrib,smul_eq_mul]
  simp [mul_sub,Finset.sum_sub_distrib,Pi.single_apply]

/-- First moment check on the column forms. -/
theorem moment : ∑ i, w i • b.F i = 0 := by
  funext u
  simp only [Finset.sum_apply,F,encode,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_add,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp [Pi.single_apply,w,b.ho,b.ha]

end Checks
end Incidence.BilinearTensor.Parity
