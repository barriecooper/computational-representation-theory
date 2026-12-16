module

public import CRT.Algebraic.Deformation.ForestResponse
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/-! # Lifting one coefficient at any positive order, without factorials -/

@[expose] public section

namespace Incidence.PortJet
noncomputable section
open Polynomial
private theorem mul0 {R : Type} [CommRing R] (x y : R[X]) : (x*y).coeff 0 = x.coeff 0 * y.coeff 0 := by simp [coeff_mul]

variable {R I : Type} [CommRing R] [Fintype I]

def bump (n : ℕ) (x : R[X]) (e : R) : R[X] := x + X^n * C e

/-- The difference quotient has a polynomial witness even over rings
with zero divisors. Only its constant term is needed. -/
theorem increment (p : MvPolynomial I R) (x : I → R[X]) (e : I → R)
    (n : ℕ) (hn : 0 < n) :
    ∃ q : R[X], MvPolynomial.aeval (fun i => bump n (x i) (e i)) p =
        MvPolynomial.aeval x p + X^n * q ∧
      q.coeff 0 = derivative p (fun i => (x i).coeff 0) e := by
  let z := fun i => (x i).coeff 0
  have base (f : MvPolynomial I R) :
      (MvPolynomial.aeval x f).coeff 0 = MvPolynomial.aeval z f := by
    induction f using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => rw [map_add,map_add,coeff_add,hf,hg]
    | mul_X f j hf =>
      rw [map_mul,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_X,mul0,hf]
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,by simp,by simp [derivative]⟩
  | add f g hf hg =>
    obtain ⟨u,hu,du⟩ := hf
    obtain ⟨v,hv,dv⟩ := hg
    refine ⟨u+v,by rw [map_add,map_add,hu,hv]; ring,?_⟩
    rw [coeff_add,du,dv]
    have h := dual_eval (f+g) z e
    rw [map_add,dual_eval,dual_eval] at h
    exact congrArg TrivSqZeroExt.snd h
  | mul_X f i hf =>
    obtain ⟨u,hu,du⟩ := hf
    refine ⟨MvPolynomial.aeval x f * C (e i) + u * bump n (x i) (e i),?_,?_⟩
    · rw [map_mul,map_mul,hu,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
      unfold bump
      ring
    have b : (bump n (x i) (e i)).coeff 0 = z i := by
      simp [bump,coeff_X_pow,hn.ne,z]
    rw [coeff_add,mul0,mul0,b,base,du,coeff_C_zero]
    have h := dual_eval (f * MvPolynomial.X i) z e
    rw [map_mul,dual_eval,MvPolynomial.aeval_X] at h
    have hs := congrArg TrivSqZeroExt.snd h
    rw [DualNumber.snd_mul] at hs
    exact hs

theorem next_coeff (p : MvPolynomial I R) (x : I → R[X]) (e : I → R)
    (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k ≤ n) :
    (MvPolynomial.aeval (fun i => bump n (x i) (e i)) p).coeff k =
      (MvPolynomial.aeval x p).coeff k +
        if k = n then derivative p (fun i => (x i).coeff 0) e else 0 := by
  obtain ⟨q,h,d⟩ := increment p x e n hn
  rw [h,coeff_add,mul_comm (X^n),coeff_mul_X_pow']
  split <;> split <;> first | rfl | omega | (subst k; simpa using d)

variable {V W L : Type} {P : RootedPorts V} {Q : RootedPorts W}
  (D : P.Decorated L) (p : Rules L R)

def termAt (a : V → Bank R[X]) (k : ℕ) (v : V) :=
  ((a v).1.coeff k,(a v).2.1.coeff k,(a v).2.2.coeff k)

def extendArc (a : V → Bank R[X]) (n : ℕ) (e : V → Bank R) (v : V) :=
  (bump n (a v).1 (e v).1,bump n (a v).2.1 (e v).2.1,bump n (a v).2.2 (e v).2.2)

def rowCoeff (a : V → Bank R[X]) (k : ℕ) (v : V) :=
  ((a v).1 - MvPolynomial.aeval (args P a v) (p (D.label v) _)).coeff k

theorem recurrence (a : V → Bank R[X]) (n : ℕ) (hn : 0 < n)
    (e : V → Bank R) (k : ℕ) (hk : k ≤ n) :
    rowCoeff D p (extendArc a n e) k = rowCoeff D p a k +
      if k = n then jacobian D p (termAt a 0) e else 0 := by
  funext v
  have b : args P (extendArc a n e) v =
      fun i => bump n (args P a v i) (args P e v i) := by
    funext i; rcases i with _|(_|_) <;> rfl
  have c : (fun i => (args P a v i).coeff 0) = args P (termAt a 0) v := by
    funext i; rcases i with _|(_|_) <;> rfl
  simp only [rowCoeff,Pi.add_apply,b,next_coeff _ _ _ n hn k hk,c,coeff_sub]
  by_cases h : k = n
  · subst k
    simp [extendArc,bump,jacobian]
    ring
  simp [extendArc,bump,coeff_X_pow,h]

/-- Earlier equations are retained. At the next order the only obstruction
is the class of the existing residual modulo allowed corrections. -/
theorem lift_iff {A : Type} [AddCommGroup A] [Module R A]
    (T : A →ₗ[R] (V → Bank R)) (a : V → Bank R[X]) (n : ℕ) (hn : 0 < n)
    (low : ∀ k < n, rowCoeff D p a k = 0) :
    (∃ u, ∀ k ≤ n, rowCoeff D p (extendArc a n (T u)) k = 0) ↔
      -rowCoeff D p a n ∈ ((jacobian D p (termAt a 0)).comp T).range := by
  constructor
  · rintro ⟨u,h⟩
    have e := h n le_rfl
    rw [recurrence D p a n hn _ _ le_rfl,ite_eq_left rfl,add_comm,add_eq_zero_iff_eq_neg] at e
    exact ⟨u,e⟩
  rintro ⟨u,hu⟩
  refine ⟨u,fun k hk => ?_⟩
  rw [recurrence D p a n hn _ k hk]
  split
  · subst k
    exact add_eq_zero_iff_eq_neg.mpr (neg_eq_iff_eq_neg.mp hu.symm)
  rw [low k (by omega),add_zero]

theorem natural {D : P.Decorated L} {E : Q.Decorated L} (f : D.Map E)
    (a : W → Bank R[X]) (k : ℕ) :
    rowCoeff D p (a ∘ f.vertex) k = rowCoeff E p a k ∘ f.vertex := by
  funext v
  have h := f.row (fun l n (b : Fin n → Bank R[X]) (u : Bank R[X]) =>
    (u.1 - MvPolynomial.aeval (slots u fun i => (b i).1) (p l n)).coeff k) a v
  exact congrFun h (a (f.vertex v))

def constantArc (z : V → Bank R) (v : V) := (C (z v).1,C (z v).2.1,C (z v).2.2)

theorem flat (z : V → Bank R) (k : ℕ) :
    rowCoeff D p (constantArc z) k = if k = 0 then residual D p z else 0 := by
  funext v
  have h (g : MvPolynomial (Slot (P.arity v)) R) :
      MvPolynomial.aeval (args P (constantArc z) v) g =
        C (MvPolynomial.aeval (args P z v) g) := by
    induction g using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => rw [map_add,hf,hg,map_add,map_add]
    | mul_X f i hf =>
      rw [map_mul,hf,map_mul,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
      rcases i with _|(_|_) <;> rfl
  unfold rowCoeff
  rw [h]
  change (C (z v).1 - C _).coeff k = _
  rw [← map_sub,coeff_C]
  split <;> rfl

theorem second_lift {A : Type} [AddCommGroup A] [Module R A]
    (T : A →ₗ[R] (V → Bank R)) (z d : V → Bank R)
    (base : residual D p z = 0) (tangent : jacobian D p z d = 0) :
    let a := extendArc (constantArc z) 1 d
    (∃ u, ∀ k ≤ 2, rowCoeff D p (extendArc a 2 (T u)) k = 0) ↔
      -rowCoeff D p a 2 ∈ ((jacobian D p z).comp T).range := by
  intro a
  have h : termAt a 0 = z := by
    funext v
    simp [a,termAt,extendArc,constantArc,bump]
  have c : termAt (constantArc z) 0 = z := by
    funext v
    simp [termAt,constantArc]
  have low (k : ℕ) (hk : k < 2) : rowCoeff D p a k = 0 := by
    unfold a
    rw [recurrence D p _ 1 (by decide) _ k (by omega),flat,c,base,tangent]
    simp
  rw [lift_iff D p T a 2 (by decide) low,h]

end
end Incidence.PortJet
