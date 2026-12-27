module

public import CRT.Algebraic.Deformation.Lifting.BranchCoupling
public import CRT.Algebraic.Deformation.Lifting.BranchDeletion

/-! # Adjoining a sink leaf at a common left eigenvector

A new diagonal slot follows the eigenvalue with an infinitesimal offset.
A shear reads out the offset on the edge. This works for an arbitrary
doubled border list, without access to its approximating frames.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Branch
open Matrix Module RegularShear
variable {t n k b : ℕ}

/-- Double a rectangular transport using the same indexing as dup. -/
def both (P : Matrix (Fin n) (Fin t) ℂ) : Matrix (Fin (n+n)) (Fin (t+t)) ℂ :=
  (fromBlocks P 0 0 P).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

private theorem natural (P : Matrix (Fin n) (Fin t) ℂ) (Q : Matrix (Fin t) (Fin n) ℂ)
    (A : Sq t) : both P * dup A * both Q = dup (P*A*Q) := by
  simp [both,dup,twins,submatrix_mul_equiv,fromBlocks_multiply]

/-- Rectangular embedding preserves the shared border budget of a double. -/
theorem embed (A : Fin k → Sq t) (base : (fun l => dup (A l)) ∈ budget true (t+t) k b)
    (P : Matrix (Fin n) (Fin t) ℂ) (Q : Matrix (Fin t) (Fin n) ℂ) :
    (fun l => dup (P * A l * Q)) ∈ budget true (n+n) k b := by
  have h := transport_budget (both P) (both Q) (limit := true) (T := fun l => dup (A l)) base
  simpa only [slice,natural] using h

private theorem shearLeaf (A E : Sq n) (d w z : ℂ) (hz : z ≠ 0)
    (left : E*A = d • E) (right : A*E = (d+z*w) • E) (nil : E*E = 0) :
    (1 - z⁻¹ • E) * A * (1 + z⁻¹ • E) = A + w • E := by
  rw [Matrix.sub_mul,Matrix.smul_mul,left,one_mul,Matrix.mul_add,mul_one,
    Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,nil,smul_zero,
    smul_zero,sub_zero,right,smul_smul,smul_smul,mul_add,← mul_assoc,
    inv_mul_cancel₀ hz,one_mul,add_smul]
  abel

/-- In an ambient list B with a vacant axis j and a common left eigenvector
at i, add a new sink leaf and its diagonal using just one further product.
The row and column conditions are expressed as multiplication by the edge. -/
theorem leaf (B : Fin k → Sq n) (d w : Fin k → ℂ) (i j : Fin n) (ne : i ≠ j)
    (base : (fun l => dup (B l)) ∈ budget true (n+n) k b)
    (row : ∀ l, single j i 1 * B l = d l • single j i 1)
    (col : ∀ l, B l * single j i 1 = 0) :
    (fun l => dup (B l + d l • single j j 1 + w l • single j i 1)) ∈
      budget true (n+n) k (b+1) := by
  let X := fun (z : ℂ) l => dup (B l + (d l + z*w l) • single j j 1 + w l • single j i 1)
  have e : X 0 = fun l => dup (B l + d l • single j j 1 + w l • single j i 1) := by
    simp [X]
  rw [← e]
  apply moving X (by unfold X;fun_prop)
  intro z hz
  let A := fun l => B l + (d l + z*w l) • single j j 1
  have a : (fun l => dup (A l)) ∈ budget true (n+n) k (b+1) := by
    apply restore _ _ (fun _ : Fin 1 => j) (fun _ => j) (fun l _ => d l + z*w l) base
    intro l
    simp [A]
  let E : Sq n := single j i 1
  refine ⟨_,dup (1-z⁻¹ • E),dup (1+z⁻¹ • E),a,fun l => ?_⟩
  rw [dup_mul,dup_mul]
  exact congrArg dup (shearLeaf (A l) E (d l) (w l) z hz
    (by simp only [A,Matrix.mul_add,Matrix.mul_smul,E,row];simp [ne])
    (by simp only [A,Matrix.add_mul,Matrix.smul_mul,E,col];simp)
    (by simp [E,ne]))

/-- Insert a vacant axis at zero, shifting the old axes by one. -/
def vacant (A : Sq t) : Sq (t+1) :=
  let J : Matrix (Fin (t+1)) (Fin t) ℂ := Matrix.of fun x y => if x = y.succ then 1 else 0
  J * A * J.transpose

/-- On old axes the inserted matrix agrees with the old action. -/
theorem old (A : Sq t) (i l : Fin t) : vacant A i.succ l.succ = A i l := by
  simp [vacant,Matrix.mul_apply]

/-- Adjoin a new sink to an old source, keeping the existing list and
increasing the number of paired products by just one. -/
theorem grow (A : Fin k → Sq t) (d w : Fin k → ℂ) (i : Fin t)
    (base : (fun l => dup (A l)) ∈ budget true (t+t) k b)
    (source : ∀ l y, A l i y = if i = y then d l else 0) :
    (fun l => dup (vacant (A l) + d l • single 0 0 1 + w l • single 0 i.succ 1)) ∈
      budget true (t+1+(t+1)) k (b+1) := by
  let J : Matrix (Fin (t+1)) (Fin t) ℂ := Matrix.of fun x y => if x = y.succ then 1 else 0
  have nn (y : Fin t) : (0 : Fin (t+1)) ≠ y.succ := (Fin.succ_ne_zero y).symm
  apply leaf (fun l => vacant (A l)) d w i.succ 0 (Fin.succ_ne_zero _) (embed A base J J.transpose)
  · intro l
    ext x y
    by_cases h : x = 0
    · subst x
      cases y using Fin.cases with
      | zero => simp [vacant,Matrix.mul_apply,nn]
      | succ y => simp [old,source,single_apply]
    simp [h,Ne.symm h]
  intro l
  ext x y
  simp [vacant,Matrix.mul_apply,single_apply,ite_and,nn]

variable {m : ℕ}

/-- The old full list on shifted axes plus a sink at zero. The new
independent arrow comes first, followed by identity and the old arrows. -/
def sprout (G : Diagram t m) (i : Fin t) (l : Fin (m+2)) : Sq (t+1) :=
  let x := Fin.tail (Pi.single l 1 : Fin (m+2) → ℂ)
  vacant ((rep G).act x) + x 0 • single 0 0 1 + (Pi.single l 1 : Fin (m+2) → ℂ) 0 • single 0 i.succ 1

private theorem unitSprout (G : Diagram t m) (i : Fin t) :
    sprout G i (Fin.succ 0) = 1 := by
  have x : Fin.tail (Pi.single (Fin.succ 0) 1 : Fin (m+2) → ℂ) = Pi.single 0 1 := by
    funext y; simp only [Fin.tail,Pi.single_apply,Fin.succ_inj]
  have a : (rep G).act (Pi.single 0 1) = 1 := (rep G).identity
  simp only [sprout,x,a,Pi.single_eq_same,one_smul,Pi.single_eq_of_ne (Fin.succ_ne_zero _).symm,
    zero_smul,add_zero]
  have nn (y : Fin t) : (0 : Fin (t+1)) ≠ y.succ := (Fin.succ_ne_zero y).symm
  ext a b
  cases a using Fin.cases <;> cases b using Fin.cases
  · simp [vacant,Matrix.mul_apply,nn]
  · simp [vacant,Matrix.mul_apply,nn]
  · simp [vacant,Matrix.mul_apply,nn]
  · simp [old,nn,Matrix.one_apply]

/-- Every folded forest may acquire an independent sink leaf at any
nonsink, including an isolate used for the fold. The full list is minimum. -/
theorem sproutMinimum {F G : Diagram t m} (c : Fold F G) (h : Forest F)
    (i : Fin t) (hi : ∀ e, i ≠ G.dst e) :
    IsLeast {r | (fun l => dup (sprout G i l)) ∈ budget true (t+1+(t+1)) (m+2) r} (t+1) := by
  let x := fun l : Fin (m+2) => Fin.tail (Pi.single l 1 : Fin (m+2) → ℂ)
  have w := c.budgetOfFold h x
  simp only [repeatAct] at w
  constructor
  · apply grow _ (fun l => x l 0) (fun l => (Pi.single l 1 : Fin (m+2) → ℂ) 0) i w
    intro l y
    have z : arrows G (edges (x l)) i y = 0 := by
      by_contra n
      obtain ⟨e,r,_⟩ := locate G n
      exact hi e r.symm
    change (x l 0 • (1 : Sq t) + arrows G (edges (x l))) i y = _
    simp [z,Matrix.one_apply]
  intro r hr
  apply regular_budget_lower (fun l => dup (sprout G i l)) (Pi.single (Fin.succ 0) 1)
    _ (budget.border (limit := true) hr)
  have unit : mixedContraction (fun l => dup (sprout G i l)) (Pi.single (Fin.succ 0) 1) = 1 := by
    ext a b
    simp only [mixedContraction,Pi.single_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,unitSprout,dup_one]
  rw [unit,det_one]
  exact isUnit_one

end Incidence.BilinearTensor.Branch
