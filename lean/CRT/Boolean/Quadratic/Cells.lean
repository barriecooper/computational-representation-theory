module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import CRT.Boolean.Circuits.Core

/-!
# Independent quadratic AND gates

On a finite binary space, a product independent modulo affine functions of
its two operands, with all three functions quadratic, is itself an affine
product. The four joint fibres have quadratic indicators. Each meets every
translate of some plane, so equality forces a unique point per translate.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic

/-- Binary field for both truth values and the scalar action on inputs. -/
abbrev F := ZMod 2

/-- The binary truth value used by the existing circuit interpreter. -/
def bit (x : Bool) : F := if x then 1 else 0

theorem and_eval {I W : Type} (x : I → Bool) (s : W → Bool) (i j : W) :
    bit (BooleanCircuit.Node.eval x s (.and i j)) = bit (s i) * bit (s j) := by
  simp only [BooleanCircuit.Node.eval]
  cases s i <;> cases s j <;> decide

theorem bit_xor (x y : Bool) : bit (x ^^ y) = bit x + bit y := by decide +revert

variable {V : Type} [AddCommGroup V]

/-- Doubling any vector over the binary field gives zero. -/
theorem twice [Module F V] (x : V) : x+x = 0 := by
  simpa [add_smul] using congrArg (fun c : F => c • x) (CharTwo.add_self_eq_zero (1 : F))

/-- Linear observation on *all* truth tables. Its kernel consists of a
constant plus an additive map (hence binary linear on binary spaces). -/
def pol : (V → F) →ₗ[F] (V → V → F) where
  toFun f x y := f (x+y) + f x + f y + f 0
  map_add' f g := by ext x y; simp only [Pi.add_apply]; abel
  map_smul' c f := by ext x y; simp [smul_eq_mul, mul_add]

/-- Binary first difference along a translation. It is affine for every direction precisely for quadratic functions. -/
def diff (f : V → F) (a : V) : V → F := fun x => f (x+a) + f x

/-- Degree at most two by finite differences. -/
def Quad (f : V → F) := ∀ a, pol (diff f a) = 0

/-- Quadratic truth tables are closed under binary XOR. -/
theorem Quad.add {f g : V → F} (hf : Quad f) (hg : Quad g) : Quad (f+g) := by
  intro a
  have e : diff (f+g) a = diff f a + diff g a := by ext; simp [diff]; abel
  rw [e, map_add, hf, hg, add_zero]

/-- Constant outputs require no products. -/
theorem const_pol (c : F) : pol (fun _ : V => c) = 0 := by
  ext x y
  change c + c + c + c = 0
  simp [CharTwo.add_self_eq_zero]

variable [Fintype V]

private def wt (f : V → F) := ∑ x, (f x).val

private theorem plane (f : V → F) (hf : Quad f) (hn : pol f ≠ 0) :
    Fintype.card V ≤ 4 * wt f ∧
    (4 * wt f ≤ Fintype.card V → ∃ l r, pol l = 0 ∧ pol r = 0 ∧ f = l*r) := by
  obtain ⟨a,b,hab⟩ : ∃ a b, pol f a b ≠ 0 := by
    by_contra! h
    exact hn (funext fun a => funext fun b => h a b)
  let count (x : V) := (f x).val + (f (x+a)).val + (f (x+b)).val + (f (x+(a+b))).val
  have pos (x : V) : 1 ≤ count x := by
    have e := congrFun (congrFun (hf a) x) b
    change (f (x+b+a) + f (x+b)) + (f (x+a) + f x) + (f (b+a) + f b) +
      (f (0+a) + f 0) = 0 at e
    rw [add_assoc x, add_comm b a, zero_add] at e
    change f (a+b) + f a + f b + f 0 ≠ 0 at hab
    by_contra! h
    unfold count at h
    have z (u : F) (hu : u.val = 0) : u = 0 := by exact (ZMod.val_eq_zero u).mp hu
    rw [z (f x) (by omega), z (f (x+a)) (by omega), z (f (x+b)) (by omega),
      z (f (x+(a+b))) (by omega)] at e
    apply hab
    rw [← e]
    abel
  have shift (u : V) : ∑ x, (f (x+u)).val = wt f :=
    Fintype.sum_equiv (Equiv.addRight u) _ (fun x => (f x).val) (fun _ => rfl)
  have total : ∑ x, count x = 4 * wt f := by
    simp only [count, Finset.sum_add_distrib, shift, wt]
    omega
  have ones : ∑ _ : V, (1 : ℕ) = Fintype.card V := by simp
  constructor
  · rw [← total, ← ones]
    exact Finset.sum_le_sum fun x _ => pos x
  intro he
  refine ⟨diff f a, diff f b, hf a, hf b, ?_⟩
  funext x
  have ub : count x ≤ 1 := by
    by_contra! h
    have t := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => pos i)
      ⟨x, Finset.mem_univ _, h⟩
    omega
  exact (show ∀ u v w : F, u.val + v.val + w.val ≤ 1 → u = (v+u)*(w+u) by decide)
    (f x) (f (x+a)) (f (x+b)) (by unfold count at ub; omega)

/-- Even nonlinear operands give an affine product if the product adds
a new class and all three truth tables have degree at most two. -/
theorem independent_product (S : Submodule F (V → V → F)) (f g : V → F)
    (hf : Quad f) (hg : Quad g) (hp : Quad (f*g))
    (ha : pol f ∈ S) (hb : pol g ∈ S) (hn : pol (f*g) ∉ S) :
    ∃ l r, pol l = 0 ∧ pol r = 0 ∧ f*g = l*r := by
  let p := f*g
  let u : V → F := fun _ => 1
  have hu : Quad u := by
    intro a
    exact const_pol (1+1)
  have lower (z : V → F) (hz : Quad z) (hm : pol z ∈ S) :
      Fintype.card V ≤ 4 * wt (p+z) := by
    apply (plane _ (hp.add hz) ?_).1
    intro e
    rw [map_add] at e
    apply hn
    change pol p ∈ S
    rw [eq_neg_of_add_eq_zero_left e]
    exact S.neg_mem hm
  have h₁ := lower f hf ha
  have h₂ := lower g hg hb
  have h₃ := lower (f+g+u) ((hf.add hg).add hu) (by
    rw [map_add, map_add, show pol u = 0 from const_pol 1, add_zero]
    exact S.add_mem ha hb)
  have total : wt p + wt (p+f) + wt (p+g) + wt (p+(f+g+u)) = Fintype.card V := by
    unfold wt
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have e : ∀ a b : F, (a*b).val + (a*b+a).val + (a*b+b).val +
        (a*b+(a+b+1)).val = 1 := by decide
    simp only [p, u, Pi.add_apply, Pi.mul_apply, e]
    simp
  apply (plane p hp (fun h => hn (h.symm ▸ S.zero_mem))).2
  omega

end Incidence.BooleanQuadratic
