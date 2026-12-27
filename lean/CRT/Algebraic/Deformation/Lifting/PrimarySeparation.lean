module

public import CRT.Algebraic.Deformation.Lifting.PrimaryTest
public import CRT.Algebraic.Deformation.Lifting.ParityMinors

/-!
# Equal characters and unequal minimality in every even size from ten

The parity family has exactly one surviving graded dimension in every
degree from the input dimension on. Compare it with the paired regular
deformation of the very same abstract square-zero algebra.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Parity
open Matrix Module Graded RegularShear
variable {t : ℕ}

/-- Support on two distinct rows gives a factorisation of width two. -/
theorem two_rows {n : ℕ} (M : Sq n) (i j : Fin n) (e : i ≠ j)
    (h : ∀ r c, r ≠ i → r ≠ j → M r c = 0) : M.rank ≤ 2 := by
  let U : Matrix (Fin n) (Fin 2) ℂ := Matrix.of fun r l => if r = ![i,j] l then 1 else 0
  let V : Matrix (Fin 2) (Fin n) ℂ := Matrix.of fun l c => M (![i,j] l) c
  have m : M = U * V := by
    ext r c
    by_cases x : r = i
    · subst r; simp [Matrix.mul_apply,Fin.sum_univ_two,U,V,e]
    by_cases y : r = j
    · subst r; simp [Matrix.mul_apply,Fin.sum_univ_two,U,V,e.symm]
    simp [Matrix.mul_apply,Fin.sum_univ_two,U,V,x,y,h r c x y]
  rw [m]
  exact (rank_mul_le_left _ _).trans U.rank_le_width

namespace Checks
variable (b : Checks t)

/-- The pivot direction has only two supported rows. -/
theorem thin : (mixedContraction b.action.slices (Pi.single b.a 1)).rank ≤ 2 := by
  rw [RadicalAction.evaluate,RadicalAction.formula]
  simp only [Pi.single_eq_of_ne b.ne,zero_smul,zero_add]
  apply two_rows _ (left b.o) (left b.a) (by simp [left,b.ne])
  intro r c hr hs
  obtain ⟨i,rfl⟩ := (@finSumFinEquiv t t).surjective r
  obtain ⟨j,rfl⟩ := (@finSumFinEquiv t t).surjective c
  cases i <;> cases j <;>
    simp only [action,LinearMap.comp_apply,upper,LinearMap.coe_mk,AddHom.coe_mk,submatrix_apply,
      Equiv.symm_apply_apply,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
      fromBlocks_apply₂₂,Matrix.zero_apply]
  simp only [left,ne_eq,Equiv.apply_eq_iff_eq,Sum.inl.injEq] at hr hs
  simp [array,hr,hs,b.pivot]

/-- The upper bound is sharp in all sufficiently high degrees. -/
theorem hilbert (h : 5 ≤ t) (k : ℕ) (big : 2*t ≤ 3+k) : H b.action.slices k = 1 := by
  refine le_antisymm (b.small h k big) ?_
  apply points (fun _ : Fin 1 => Pi.single b.a 1) _ (fun _ => b.thin)
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  fin_cases i
  simpa using congrFun hc b.a

/-- The graded obstruction forces at least one additional product. -/
theorem lower (h : 5 ≤ t) {r : ℕ} (hr : b.action.slices ∈ budget true (t+t) t r) :
    t < r := by
  have le := regular_budget_lower (t := t) b.action.slices (Pi.single b.o 1)
    (by rw [RadicalAction.normalized]; simp) (budget.border hr)
  by_contra! e
  have eq := le_antisymm e le
  subst r
  have c := border (b.action.independent (b.faithful h)) hr (2*t)
  rw [b.hilbert h _ (by omega)] at c
  omega

end Checks

/-- Uniform separation with faithful input actions, equal algebra dimension,
an abstract algebra equivalence, and matching trace and characteristic
polynomial on the entire coefficient space. -/
theorem separation (h : 5 ≤ t) :
    ∃ (o : Fin t) (A B : RadicalAction t (t+t) o),
      Function.Injective A.act ∧ Function.Injective B.act ∧
      finrank ℂ (joint A.slices) = t ∧ finrank ℂ (joint B.slices) = t ∧
      Nonempty (joint A.slices ≃ₐ[ℂ] joint B.slices) ∧
      (∀ u, (A.act u).trace = (B.act u).trace ∧ (A.act u).charpoly = (B.act u).charpoly) ∧
      IsLeast {r | A.slices ∈ budget true (t+t) t r} t ∧
      ∀ r, B.slices ∈ budget true (t+t) t r → t < r := by
  let b : Checks t := ⟨⟨0,by omega⟩,⟨1,by omega⟩,rfl,rfl⟩
  let A := good b.o
  have ha : Function.Injective A.act := faithful _
  have hb := b.faithful h
  refine ⟨b.o,A,b.action,ha,hb,A.dimension ha,b.action.dimension hb,
    ⟨A.compare _ ha hb⟩,fun u => ?_,?_,fun _ hr => b.lower h hr⟩
  · exact ⟨(A.character u).1.trans (b.action.character u).1.symm,
      (A.character u).2.trans (b.action.character u).2.symm⟩
  · exact minimum (T := A.slices) (b := Pi.single b.o 1) b.o
      (fun i => Pi.single i 1) 1 1 (fun i => by rw [Matrix.one_mul,Matrix.mul_one]; rfl)
      (by rw [A.normalized]; simp)

end Incidence.BilinearTensor.Parity
