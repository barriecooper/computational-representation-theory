module

public import Mathlib.Algebra.MvPolynomial.Monad
public import CRT.Representations.Morphisms.Descent
public import CRT.Representations.Morphisms.Linear
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.DualNumber

/-!
# Polynomial gate rows and their dual-number semantics

One scalar state, external input and label parameter live at each vertex.
A local polynomial reads the latter two and one coordinate per ordered
operand. No acyclicity is needed to differentiate the simultaneous system.
-/

@[expose] public section

namespace Incidence.PortJet

open MvPolynomial TrivSqZeroExt
noncomputable section

variable {R I : Type} [CommRing R] [Fintype I]

def jet (x dx : R) : DualNumber R := ⟨x,dx⟩

/-- Scalar specialization of the input-jet calculation for an arbitrary
finite set of slots, before identifying any ports. -/
def derivative (p : MvPolynomial I R) (x : I → R) : (I → R) →ₗ[R] R where
  toFun v := ∑ i, aeval x (pderiv i p) * v i
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum, mul_left_comm]

theorem dual_eval (p : MvPolynomial I R) (x v : I → R) :
    aeval (fun i => jet (x i) (v i)) p = jet (aeval x p) (derivative p x v) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,aeval_C,show derivative (C c) x v = 0 by simp [derivative]]
    rfl
  | add f g hf hg =>
    rw [map_add,hf,hg,map_add]
    apply TrivSqZeroExt.ext
    · rfl
    change derivative f x v + derivative g x v = derivative (f+g) x v
    simp [derivative,add_mul,Finset.sum_add_distrib]
  | mul_X f j hf =>
    rw [map_mul,hf,aeval_X,map_mul,aeval_X]
    apply TrivSqZeroExt.ext
    · rfl
    rw [DualNumber.snd_mul]
    change aeval x f * v j + derivative f x v * x j = derivative (f * X j) x v
    simp only [derivative,LinearMap.coe_mk,AddHom.coe_mk,pderiv_mul,
      map_add,map_mul,aeval_X,add_mul,Finset.sum_add_distrib]
    rw [Finset.sum_mul]
    have h : (∑ i, aeval x f * aeval x (pderiv i (X j : MvPolynomial I R)) * v i) =
        aeval x f * v j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        rw [pderiv_X_of_ne hij.symm,map_zero,mul_zero,zero_mul]
      · simp
    rw [h,add_comm (aeval x f * v j)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl

abbrev Slot (n : ℕ) := Unit ⊕ Unit ⊕ Fin n
abbrev Bank (R : Type) := R × R × R
abbrev Rules (L R : Type) [CommRing R] := L → (n : ℕ) → MvPolynomial (Slot n) R

variable {V W L : Type} {P : RootedPorts V} {Q : RootedPorts W}
    (D : P.Decorated L) (p : Rules L R)

/-- State is the first component. The second and third are prescribed
external data, including the coordinates of nullary input rows. -/
def slots {n : ℕ} (u : Bank R) (a : Fin n → R) : Slot n → R
  | .inl _ => u.2.1
  | .inr (.inl _) => u.2.2
  | .inr (.inr i) => a i

def args (P : RootedPorts V) (z : V → Bank R) (v : V) : Slot (P.arity v) → R :=
  slots (z v) (fun i => (z (P.operand v i)).1)

def residual (z : V → Bank R) (v : V) :=
  (z v).1 - aeval (args P z v) (p (D.label v) (P.arity v))

/-- The simultaneous Jacobian. Coincident sources still appear once per
slot in the sum defining the derivative. -/
def jacobian (z : V → Bank R) : (V → Bank R) →ₗ[R] (V → R) where
  toFun d v := (d v).1 - derivative (p (D.label v) (P.arity v)) (args P z v) (args P d v)
  map_add' d e := by
    funext v
    have eq : args P (d+e) v = args P d v + args P e v := by
      funext i; rcases i with _|(_|_) <;> rfl
    rw [eq,map_add]
    exact add_sub_add_comm _ _ _ _
  map_smul' c d := by
    funext v
    have eq : args P (c • d) v = c • args P d v := by
      funext i; rcases i with _|(_|_) <;> rfl
    rw [eq,map_smul]
    exact (smul_sub c _ _).symm

def dualResidual (z d : V → Bank R) (v : V) :=
  jet (z v).1 (d v).1 -
    aeval (fun i => jet (args P z v i) (args P d v i)) (p (D.label v) (P.arity v))

theorem coefficient (z d : V → Bank R) (v : V) :
    dualResidual D p z d v = jet (residual D p z v) (jacobian D p z d v) := by
  rw [dualResidual,dual_eval]
  rfl

/-- Infinitesimal solutions above a compatible base are exactly the kernel. -/
theorem tangent_iff {z : V → Bank R} (h : residual D p z = 0) (d : V → Bank R) :
    dualResidual D p z d = 0 ↔ d ∈ (jacobian D p z).ker := by
  rw [LinearMap.mem_ker]
  constructor
  · intro e
    funext v
    exact congrArg TrivSqZeroExt.snd ((coefficient D p z d v).symm.trans (congrFun e v))
  intro e
  funext v
  rw [coefficient,h,e]
  rfl

variable {D} {E : Q.Decorated L}

/-- Nonlinear residuals commute with duplication even away from a solution. -/
theorem residual_pull (f : D.Map E) (z : W → Bank R) :
    residual D p (z ∘ f.vertex) = residual E p z ∘ f.vertex := by
  funext v
  have h := f.row (fun l n (a : Fin n → Bank R) (u : Bank R) =>
    aeval (slots u fun i => (a i).1) (p l n)) z v
  exact congrArg ((z (f.vertex v)).1 - ·) (congrFun h (z (f.vertex v)))

/-- Moving both input and parameter slots, as well as internal values. -/
theorem jacobian_pull (f : D.Map E) (z d : W → Bank R) :
    jacobian D p (z ∘ f.vertex) (d ∘ f.vertex) = jacobian E p z d ∘ f.vertex := by
  funext v
  have h := f.row (fun l n (a : Fin n → Bank R × Bank R) (u : Bank R × Bank R) =>
    derivative (p l n) (slots u.1 fun i => (a i).1.1) (slots u.2 fun i => (a i).2.1))
    (fun w => (z w,d w)) v
  exact congrArg ((d (f.vertex v)).1 - ·) (congrFun h (z (f.vertex v),d (f.vertex v)))

/-- Pull parameter values back along the slot labels, tying every repeated label. -/
def copy (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] (f : V → W) :
    (W → A) →ₗ[R] (V → A) where
  toFun x := x ∘ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem square (f : D.Map E) (z : W → Bank R) :
    (copy R (Bank R) f.vertex,copy R R f.vertex) ∈
      LinearRepresentation.squares (jacobian E p z) (jacobian D p (z ∘ f.vertex)) :=
  jacobian_pull p f z

theorem chain {K : Type} [Fintype K] (g : K → MvPolynomial I R)
    (f : MvPolynomial K R) (x v : I → R) :
    derivative (bind₁ g f) x v =
      derivative f (fun i => aeval x (g i)) (fun i => derivative (g i) x v) := by
  have h := dual_eval (bind₁ g f) x v
  rw [aeval_bind₁,aeval_bind₁] at h
  simp only [dual_eval] at h
  exact congrArg TrivSqZeroExt.snd h.symm

def pack (x a b : V → R) (v : V) : Bank R := (x v,a v,b v)

theorem triangular (wf : WellFounded P.toOperandPorts.Depends)
    (step : ∀ v, (Fin (P.arity v) → R) → R) (r : V → R) :
    ∃! x : V → R, (fun v => x v - step v (fun i => x (P.operand v i))) = r := by
  let x := wf.fix (C := fun _ => R) fun v rec => step v (fun i => rec _ ⟨i,rfl⟩) + r v
  have eq (v) : x v = step v (fun i => x (P.operand v i)) + r v := by
    unfold x
    rw [WellFounded.fix_eq]
  refine ⟨x,funext fun v => sub_eq_iff_eq_add'.mpr (eq v),?_⟩
  intro y hy
  funext v
  induction v using wf.induction with
  | h v ih =>
    rw [sub_eq_iff_eq_add'.mp (congrFun hy v),eq]
    exact congrArg (fun u => step v u + r v) (funext fun i => ih _ ⟨i,rfl⟩)

variable (D)

theorem nonlinear (wf : WellFounded P.toOperandPorts.Depends) (a b r : V → R) :
    ∃! x, residual D p (pack x a b) = r :=
  triangular wf (fun v u => aeval (slots (0,a v,b v) u) (p (D.label v) _)) r

theorem response (wf : WellFounded P.toOperandPorts.Depends)
    (z : V → Bank R) (da db r : V → R) :
    ∃! dx, jacobian D p z (pack dx da db) = r :=
  triangular wf (fun v u =>
    derivative (p (D.label v) _) (args P z v) (slots (0,da v,db v) u)) r

def internalMap (z : V → Bank R) : (V → R) →ₗ[R] (V → R) :=
  (jacobian D p z).comp
    ({ toFun := fun x => pack x 0 0
       map_add' := by intros; ext <;> simp [pack]
       map_smul' := by intros; ext <;> simp [pack] } : (V → R) →ₗ[R] (V → Bank R))

def internalEquiv (wf : WellFounded P.toOperandPorts.Depends) (z : V → Bank R) :
    (V → R) ≃ₗ[R] (V → R) :=
  LinearEquiv.ofBijective (internalMap D p z)
    ⟨fun {_x y} h => (response D p wf z 0 0 (internalMap D p z y)).unique h rfl,
      fun r => (response D p wf z 0 0 r).exists⟩

theorem output_iff (wf : WellFounded P.toOperandPorts.Depends)
    (z : V → Bank R) (da db r x : V → R) (h : jacobian D p z (pack x da db) = r)
    (y : Fin P.outputCount → R) :
    (∃ u, jacobian D p z (pack u da db) = r ∧ u ∘ P.output = y) ↔ x ∘ P.output = y := by
  constructor
  · rintro ⟨u,hu,e⟩
    rw [(response D p wf z da db r).unique h hu,e]
  exact fun e => ⟨x,h,e⟩

theorem internal_pull {D : P.Decorated L} (f : D.Map E) (z : W → Bank R) (x : W → R) :
    internalMap D p (z ∘ f.vertex) (x ∘ f.vertex) = internalMap E p z x ∘ f.vertex :=
  jacobian_pull p f z (pack x 0 0)

end
end Incidence.PortJet
