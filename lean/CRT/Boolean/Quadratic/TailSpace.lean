module

public import CRT.Boolean.Quadratic.PairFrontier

/-! # Fresh directions in the second part of a computation

On a slice where a prefix is affine, each subsequent AND consumes at most
two directions of simultaneous translation invariance modulo constants.
If it consumes both, its product cannot look affine. If that product plus
an old readout looks quadratic, both operands already look affine.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic.Pairs

open Module Submodule
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]

/-- An arbitrary ordered continuation of a store with s paid gates. -/
inductive Tail (S : Space V) : ℕ → Space V → Prop
  | nil : Tail S 0 S
  | gate {s A} (prev : Tail S s A) (f g : V → F)
      (left : pol f ∈ A) (right : pol g ∈ A) : Tail S (s+1) (push A (f*g))

/-- Cut a semantic trace without changing its intermediate store. -/
theorem cut {m n : ℕ} {T : Space V} (t : Trace false (m+n) T) :
    ∃ S, Trace false m S ∧ Tail S n T := by
  induction n generalizing T with
  | zero => exact ⟨T,t,.nil⟩
  | succ n ih =>
    rw [Nat.add_succ] at t
    cases t with
    | gate p f g a b _ =>
      obtain ⟨S,h,k⟩ := ih p
      exact ⟨S,h,k.gate f g a b⟩

/-- Directions on the slice which preserve every wire up to a constant. -/
def Quiet [Module F W] (φ : W → V) (S : Space V) (U : Submodule F W) :=
  ∀ f, pol f ∈ S → ∀ x ∈ U, ∀ y, pol (f ∘ φ) x y = 0

/-- A fresh direction for each of the two operands, with the other fixed. -/
def Fresh (φ : W → V) [Module F W] (U : Submodule F W) (f g : V → F) :=
  ∀ a b : F, ∃ x ∈ U, diff (f ∘ φ) x = (fun _ => a) ∧ diff (g ∘ φ) x = (fun _ => b)

variable [Module F W] {φ : W → V} {U : Submodule F W} {S : Space V}
  {f g u : V → F}

/-- All allowed shifts have constant derivative along a quiet direction. -/
theorem Quiet.shift (q : Quiet φ S U) (h : pol f ∈ S) {x} (m : x ∈ U) :
    diff (f ∘ φ) x = (fun _ => f (φ x) + f (φ 0)) := by
  funext y
  have e := q f h x m y
  change f (φ (x+y)) + f (φ x) + f (φ y) + f (φ 0) = 0 at e
  change f (φ (y+x)) + f (φ y) = _
  rw [add_comm y x]
  exact (show ∀ a b c d : F, a+b+c+d=0 → a+c=b+d by decide) _ _ _ _ e

private theorem changeOne (a : Fresh φ U f g) (q : Quiet φ S U) (h : pol u ∈ S) :
    ∃ x c, diff ((u+f*g) ∘ φ) x = g ∘ φ + fun _ => c := by
  obtain ⟨x,m,b,d⟩ := a 1 0
  refine ⟨x,u (φ x) + u (φ 0),?_⟩
  funext y
  have i : f (φ (y+x)) + f (φ y) = 1 := congrFun b y
  have j : g (φ (y+x)) + g (φ y) = 0 := congrFun d y
  have k : u (φ (y+x)) + u (φ y) = u (φ x) + u (φ 0) := congrFun (q.shift h m) y
  simp only [diff,Function.comp_apply,Pi.add_apply,Pi.mul_apply]
  exact (show ∀ a b c d e f z : F, a+b=1 → c+d=0 → e+f=z →
    e+a*c+(f+b*d)=d+z by decide) _ _ _ _ _ _ _ i j k

/-- A fresh product cannot be cancelled to an affine wire by an old shift. -/
theorem Fresh.high (a : Fresh φ U f g) (q : Quiet φ S U) (h : pol u ∈ S) :
    pol ((u+f*g) ∘ φ) ≠ 0 := by
  intro p
  obtain ⟨x,c,e⟩ := changeOne a q h
  obtain ⟨y,_,_,j⟩ := a 0 1
  have t := congrFun j 0
  have k := congrFun (congrFun p y) x
  let v := (u+f*g) ∘ φ
  change v (y+x) + v y + v x + v 0 = 0 at k
  have l : v (y+x) + v y = g (φ y) + c := congrFun e y
  have r : v x + v 0 = g (φ 0) + c := by simpa only [diff,v,zero_add,Pi.add_apply,Function.comp_apply] using congrFun e 0
  change g (φ (0+y)) + g (φ 0) = 1 at t
  rw [zero_add] at t
  exact (show ∀ a b d e c : F, a+b+d=0 → a=e+c → b+d=(e+1)+c → False by decide)
    _ _ _ _ _ k l (by rw [r,← t,← add_assoc,twice,zero_add])

/-- A quadratic readout using a fresh product forces its operands affine
on the slice, without a degree condition on the old readout. -/
theorem Fresh.low (a : Fresh φ U f g) (q : Quiet φ S U) (h : pol u ∈ S)
    (p : Quad ((u+f*g) ∘ φ)) : pol (f ∘ φ) = 0 ∧ pol (g ∘ φ) = 0 := by
  have step {v w : V → F} (b : Fresh φ U v w) (k : Quad ((u+v*w) ∘ φ)) :
      pol (w ∘ φ) = 0 := by
    obtain ⟨x,c,e⟩ := changeOne b q h
    simpa only [e,map_add,const_pol,add_zero] using k x
  exact ⟨step (fun i j => by
    obtain ⟨x,m,l,r⟩ := a j i
    exact ⟨x,m,r,l⟩) (by rwa [mul_comm]),step a p⟩


variable [FiniteDimensional F W]

/-- At most two dimensions are lost. At a full loss both operand increments
can be prescribed independently, even when the original wires are nonlinear. -/
theorem Quiet.step (q : Quiet φ S U) (a : pol f ∈ S) (b : pol g ∈ S) :
    ∃ D : Submodule F W, Quiet φ (push S (f*g)) D ∧
      finrank F U ≤ finrank F D + 2 ∧
      (finrank F D + 2 ≤ finrank F U → Fresh φ U f g) := by
  obtain ⟨l,hl⟩ := linear_part U (f ∘ φ) (fun x h y _ => q _ a x h y)
  obtain ⟨r,hr⟩ := linear_part U (g ∘ φ) (fun x h y _ => q _ b x h y)
  let L := l.prod r
  let D := L.ker.map U.subtype
  have i := (equivMapOfInjective U.subtype U.subtype_injective L.ker).finrank_eq
  change finrank F L.ker = finrank F D at i
  have j := L.finrank_range_add_finrank_ker
  have k := L.range.finrank_le
  have n : finrank F (F × F) = 2 := by simp
  refine ⟨D,?_,by omega,?_⟩
  · intro v h x hx y
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
    obtain ⟨u,m,c,rfl⟩ := (readout _ _ _).mp h
    have e : (l z,r z) = ((0:F),(0:F)) := LinearMap.mem_ker.mp hz
    have ef := congrFun (q.shift a z.property) y
    have eg := congrFun (q.shift b z.property) y
    change f (φ (y+z)) + f (φ y) = f (φ z) + f (φ 0) at ef
    change g (φ (y+z)) + g (φ y) = g (φ z) + g (φ 0) at eg
    have same (a b : F) : a+b = 0 → a=b := by decide +revert
    have j1 := same _ _ ((hl z).symm.trans (congrArg Prod.fst e))
    have j2 := same _ _ ((hr z).symm.trans (congrArg Prod.snd e))
    change f (φ z) = f (φ 0) at j1
    change g (φ z) = g (φ 0) at j2
    rw [j1,twice,add_comm y] at ef
    rw [j2,twice,add_comm y] at eg
    have v : pol ((f*g) ∘ φ) z y = 0 := by
      change f (φ (↑z+y))*g (φ (↑z+y)) + f (φ z)*g (φ z) + f (φ y)*g (φ y) +
        f (φ 0)*g (φ 0) = 0
      rw [same _ _ ef,same _ _ eg,j1,j2,add_right_comm _ (f (φ 0)*_) (f (φ y)*_),twice,zero_add,twice]
    change pol (u ∘ φ + c • ((f*g) ∘ φ)) z y = 0
    rw [map_add,map_smul,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
      v,q _ m _ z.property,smul_zero,add_zero]
  · intro full x y
    have onto : Function.Surjective L := LinearMap.range_eq_top.mp
      (eq_top_of_finrank_eq (by omega))
    obtain ⟨z,hz⟩ := onto (x,y)
    have e : (l z,r z) = (x,y) := hz
    rw [Prod.mk.injEq,hl,hr] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨z,z.property,q.shift a z.property,q.shift b z.property⟩

end Incidence.BooleanQuadratic.Pairs
