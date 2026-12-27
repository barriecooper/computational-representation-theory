module

public import CRT.Algebraic.Deformation.Lifting.BranchMinors

/-!
# Simultaneous star restrictions
Use starBound with any list of distinct exponent vectors. Evaluation on the
union of stars kills the full degree piece of the minor ideal, and masking
coordinates retains each selected monomial on at least one star.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Branch
open Matrix Module RegularShear
variable {t m k : ℕ}

open Graded Submodule
open scoped Pointwise
variable (G : Diagram t m) {ι : Type} [Fintype ι]

/-- A degree word in the edge coordinates only. -/
def word (a : Fin m → ℕ) : Graded.Forms (m+1) := ∏ j, X j.succ ^ a j

private theorem membership (a : Fin m → ℕ) (s : Finset (Fin m)) :
    (∏ j ∈ s, X j.succ ^ a j) ∈ L (m+1) ^ (∑ j ∈ s, a j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.prod_insert h,Finset.sum_insert h,pow_add]
    exact mul_mem_mul (pow_mem_pow _ (coord i.succ) _) ih

/-- The accepted radical vectors for the restriction argument. -/
def Supported (G : Diagram t m) := {x : Fin m → ℂ // Star G (fun e => x e ≠ 0)}

private theorem extract (a : ι → Fin m → ℕ) (inj : Function.Injective a)
    (stars : ∀ i, Star G (fun e => a i e ≠ 0))
    (w : ι → ℂ) (h : ∀ x : Supported G, ∑ i, w i * word (a i) (point x.val) = 0)
    (j : ι) : w j = 0 := by
  classical
  let mask : Fin m → ℂ := fun e => if a j e = 0 then 0 else 1
  let b (i : ι) := w i * ∏ e, mask e ^ a i e
  let d (i : ι) := Finsupp.equivFunOnFinite.symm (a i)
  have di : Function.Injective d := Finsupp.equivFunOnFinite.symm.injective.comp inj
  have eq : ∑ i, MvPolynomial.monomial (d i) (b i) = (0 : MvPolynomial (Fin m) ℂ) := by
    apply MvPolynomial.funext
    intro y
    have s : Star G (fun e => mask e * y e ≠ 0) := by
      rw [starIff]
      have u (e) (p : mask e * y e ≠ 0) : a j e ≠ 0 := by
        intro t
        simp [mask,t] at p
      exact fun e f l r => (starIff G _).mp (stars j) e f (u e l) (u f r)
    rw [map_sum,map_zero]
    apply Eq.trans _ (h ⟨_,s⟩)
    apply Finset.sum_congr rfl
    intro i _
    rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
    simp [word,point,X,Finset.prod_apply,d,b,mul_pow,Finset.prod_mul_distrib,mul_assoc]
  have u := congrArg (fun p : MvPolynomial (Fin m) ℂ => p.coeff (d j)) eq
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,di.eq_iff,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at u
  have v : (∏ e, mask e ^ a j e) = 1 := by
    apply Finset.prod_eq_one
    intro e _
    by_cases t : a j e = 0 <;> simp [mask,t]
  simpa only [b,v,mul_one] using u

/-- Count any family of distinct degree 3+k monomials whose supports are
stars. The lower bound concerns the full scalar pencil, with no acyclicity
hypothesis. It counts a monomial only once even on overlapping stars. -/
theorem starBound (k : ℕ) (a : ι → Fin m → ℕ) (inj : Function.Injective a)
    (deg : ∀ i, ∑ e, a i e = 3+k) (stars : ∀ i, Star G (fun e => a i e ≠ 0)) :
    Fintype.card ι ≤ H (twice G).slices k := by
  let P := L (m+1) ^ (3+k)
  let E : P →ₗ[ℂ] (Supported G → ℂ) :=
    (LinearMap.pi fun x : Supported G =>
      (LinearMap.proj (point x.val) : Graded.Forms (m+1) →ₗ[ℂ] ℂ)).domRestrict P
  have mem (i) : word (a i) ∈ P := by
    unfold P word
    rw [← deg i]
    exact membership _ _
  let f (i) : E.range := ⟨E ⟨_,mem i⟩,⟨⟨_,mem i⟩,rfl⟩⟩
  have li : LinearIndependent ℂ f := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw
    apply extract G a inj stars w
    intro x
    have e := congrArg (fun u : E.range => u.val x) hw
    simpa [f,Submodule.coe_sum,Finset.sum_apply,E] using e
  have inc : relations (twice G).slices k ≤ E.ker.map P.subtype := by
    intro u hu
    exact ⟨⟨u,contained _ _ hu⟩,LinearMap.mem_ker.mpr
      (funext fun x => kill (starRank G x.property) hu),rfl⟩
  have b := finrank_mono inc
  rw [finrank_map_subtype_eq] at b
  have r := E.finrank_range_add_finrank_ker
  have l := li.fintype_card_le_finrank
  change Fintype.card ι ≤ finrank ℂ P - finrank ℂ (relations (twice G).slices k)
  omega

end Incidence.BilinearTensor.Branch
