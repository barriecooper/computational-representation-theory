module

public import CRT.Boolean.Quadratic.Pinning

/-! # A dichotomy for an arbitrary prefix

Either all wires become affine on a slice costing strictly fewer dimensions
than the number of gates, or the prefix admits a grid with a simultaneous
quadratic correction bank. The alternatives need not be exclusive.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs
open Module Submodule
variable {V : Type} [AddCommGroup V] [Module F V] {D : Set V} {m : ℕ}
  {S : Space V} {U K : Submodule F V} {x : V} {f g : V → F}

/-- Parameterize a translate by its direction subspace. -/
def slice (U : Submodule F V) (x : V) (y : U) := (y : V) + x

/-- On the slice the whole store costs zero. -/
def Cleared (S : Space V) (U : Submodule F V) (x : V) :=
  ∀ f, pol f ∈ S → pol (f ∘ slice U x) = 0

/-- Free readout on the region implies free readout on each included slice. -/
theorem Window.clear (w : Window S D m) (e : ∀ y ∈ U, y+x ∈ D) : Cleared S U x := by
  intro f h
  obtain ⟨v,i,t⟩ := w.free f h
  obtain ⟨l,p⟩ := affine_parts i
  rw [show f ∘ slice U x = ⇑(l.comp U.subtype) + fun _ => l x + v 0 from by
    funext y
    change f (↑y+x) = l y + (l x + v 0)
    rw [t (e y y.property),p,map_add,add_assoc],map_add,affine_of_linear,const_pol,add_zero]

private theorem after (p : Cleared S U x) (e : pol ((f*g) ∘ slice U x) = 0) :
    Cleared (push S (f*g)) U x := by
  intro v h
  obtain ⟨u,i,c,rfl⟩ := (readout _ _ _).mp h
  change pol (u ∘ slice U x + c • ((f*g) ∘ slice U x)) = 0
  rw [map_add,map_smul,p u i,e,smul_zero,add_zero]

private theorem affineProd {W : Type} [AddCommGroup W] {a b : W → F}
    (i : pol a = 0) (j : pol b = 0) {u v k : F} (nz : u=1 ∨ v=1)
    (e : ∀ y, u*a y + v*b y = k) : pol (a*b) = 0 := by
  obtain ⟨s,t⟩ : ∃ s t : F, ∀ y z : F, u*y+v*z=k → y*z=s*y+t*z := by
    exact (show ∀ u v k : F, u=1 ∨ v=1 →
      ∃ s t : F, ∀ y z : F, u*y+v*z=k → y*z=s*y+t*z by decide) u v k nz
  obtain ⟨t,r⟩ := t
  rw [show a*b=s • a+t • b from funext fun y => r _ _ (e y),map_add,map_smul,map_smul,
    i,j,smul_zero,smul_zero,add_zero]

variable [FiniteDimensional F V]

/-- A saving in common affine restriction dimension. -/
def Short (S : Space V) (m : ℕ) :=
  ∃ (U : Submodule F V) (x : V), finrank F V < finrank F U + m ∧ Cleared S U x

private theorem shrink (p : Short S m) (a : pol f ∈ S) (b : pol g ∈ S) :
    Short (push S (f*g)) (m+1) := by
  obtain ⟨U,x,d,e⟩ := p
  obtain ⟨l,h⟩ := affine_parts (e f a)
  obtain ⟨r,t⟩ := LinearMap.exists_extend l
  let A := U ⊓ r.ker
  have k : Cleared S A x := by
    intro v hv
    funext y z
    exact congrFun (congrFun (e v hv) ⟨y.val,y.property.1⟩) ⟨z.val,z.property.1⟩
  refine ⟨A,x,by have := cutDim U r; unfold A; omega,after k ?_⟩
  apply affineProd (k f a) (k g b) (u := 1) (v := 0) (k := (f ∘ slice U x) 0) (.inl rfl)
  intro y
  rw [one_mul,zero_mul,add_zero]
  let z : U := ⟨y.val,y.property.1⟩
  have eq : r y.val = l z := LinearMap.congr_fun t z
  exact (h z).trans (by rw [← eq,LinearMap.mem_ker.mp y.property.2,zero_add])

omit [FiniteDimensional F V] in
-- A proper image in the two-bit plane has a nonzero linear relation.
private theorem alt (l r : Dual F V) (K : Submodule F V) :
    (∃ a ∈ K, l a = 1 ∧ r a = 0) ∧ (∃ b ∈ K, l b = 0 ∧ r b = 1) ∨
    ∃ u v : F, (u=1 ∨ v=1) ∧ ∀ y ∈ K, u*l y + v*r y = 0 := by
  by_cases e : ∀ y ∈ K, l y = 0
  · exact .inr ⟨1,0,.inl rfl,by simp_all⟩
  by_cases i : ∀ y ∈ K, r y = 0
  · exact .inr ⟨0,1,.inr rfl,by simp_all⟩
  by_cases h : ∀ y ∈ K, l y = r y
  · exact .inr ⟨1,1,.inl rfl,fun y hy => by rw [one_mul,one_mul,h y hy,twice]⟩
  push Not at e i h
  obtain ⟨a,ha,u⟩ := e
  obtain ⟨b,hb,v⟩ := i
  obtain ⟨z,hz,t⟩ := h
  have one : ∀ x : F, x ≠ 0 → x = 1 := by decide
  have sol (p q : Dual F V) (y : V) (m : y ∈ K) (e : p y ≠ 0) (k : p z ≠ q z) :
      ∃ w ∈ K, p w = 1 ∧ q w = 0 := by
    by_cases j : q y = 0
    · exact ⟨y,m,one _ e,j⟩
    rcases (show ∀ x y : F, x ≠ y → (x=1 ∧ y=0) ∨ (x=0 ∧ y=1) by decide) _ _ k with c|c
    · exact ⟨z,hz,c⟩
    exact ⟨y+z,K.add_mem m hz,by rw [map_add,c.1,add_zero,one _ e],
      by rw [map_add,c.2,one _ j,twice]⟩
  obtain ⟨w,m,c,d⟩ := sol r l b hb v (Ne.symm t)
  exact .inl ⟨sol l r a ha u t,w,m,d,c⟩

/-- Prefix dichotomy. No selected architecture or assumption on which
products are used occurs in the statement. -/
theorem dichotomy (t : Trace false m S) :
    Short S m ∨ ∃ D K, Grid m D K ∧ Window S D m := by
  induction t with
  | nil => exact .inr ⟨_,_,.nil,emptyWindow⟩
  | @gate m S t f g a b _ ih =>
    rcases ih with short|⟨D,K,p,w⟩
    · exact .inl (shrink short a b)
    obtain ⟨u,hu,eu⟩ := w.free f a
    obtain ⟨v,hv,ev⟩ := w.free g b
    obtain ⟨l,el⟩ := affine_parts hu
    obtain ⟨r,er⟩ := affine_parts hv
    rcases alt l r K with ⟨⟨y,i,j⟩,z,k,h⟩|⟨s,t,n,e⟩
    · refine .inr ⟨_,_,p.add l r (u 0) (v 0) y z i k j h,
        w.extend ⟨fun x hx => p.stable x hx y i,fun x hx => p.stable x hx z k,j,h⟩ ?_⟩
      intro x hx
      rw [Pi.mul_apply,eu hx.1,ev hx.1,el,er]
      exact hx.2
    obtain ⟨U,x,_,d,k,h⟩ := p.pin (s • l+t • r) e
    have c := w.clear h
    refine .inl ⟨U,x,by omega,after c (affineProd (c f a) (c g b)
      (k := s*(l x+u 0)+t*(r x+v 0)) n ?_)⟩
    intro y
    have q : s*l y+t*r y = 0 := k y y.property
    change s*f (↑y+x)+t*g (↑y+x) = _
    rw [eu (h y y.property),ev (h y y.property),el,er,map_add,map_add r,
      add_assoc,add_assoc (r y),mul_add,mul_add t,add_add_add_comm,q,zero_add]

end Incidence.BooleanQuadratic.Pairs
