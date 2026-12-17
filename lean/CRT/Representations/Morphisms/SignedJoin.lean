module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Signed tables over a common key, without division -/

@[expose] public section
noncomputable section
namespace Incidence.Tables
open Finsupp

variable {A B C : Type} {k : Type} [Field k]

abbrev send (f : A → B) : (A →₀ k) →ₗ[k] (B →₀ k) := lmapDomain k k f

theorem compose (g : B → C) (f : A → B) (m : A →₀ k) :
    send g (send f m) = send (g ∘ f) m := mapDomain_comp.symm

theorem identity (f : A → A) (h : ∀ x, f x = x) (m : A →₀ k) :
    send f m = m := by
  rw [show f = id from funext h,send,lmapDomain_id]
  rfl

theorem injective {f : A → B} (h : Function.Injective f) :
    Function.Injective (send (k := k) f) := mapDomain_injective h

def mass : (A →₀ k) →ₗ[k] k := linearCombination k (fun _ => 1)

theorem mass_send (f : A → B) (m : A →₀ k) : mass (send f m) = mass m := by
  suffices e : mass.comp (send (k := k) f) = mass from DFunLike.congr_fun e m
  apply lhom_ext
  intro x c
  simp [send,mass]

theorem constant (b : B) (m : A →₀ k) : send (fun _ => b) m = single b (mass m) := by
  suffices e : send (k := k) (fun _ : A => b) = (lsingle b).comp mass from
    DFunLike.congr_fun e m
  apply lhom_ext
  intro x c
  simp [send,mass]

theorem supported (f : A → B) (m : A →₀ k) (b : B) (h : send f m b ≠ 0) :
    ∃ a, f a = b := by
  by_contra n
  exact h (mapDomain_of_notMem_range m b n)

theorem trim (p : A → Prop) (m : A →₀ k) (h : ∀ x, m x ≠ 0 → p x) :
    send Subtype.val (m.subtypeDomain p) = m := by
  ext x
  by_cases t : p x
  · exact mapDomain_apply_of_injective Subtype.val_injective (m.subtypeDomain p) ⟨x,t⟩
  · have z : m x = 0 := by_contra fun e => t (h x e)
    rw [z]
    exact mapDomain_of_notMem_range _ _ (by rintro ⟨⟨y,hy⟩,rfl⟩; exact t hy)

variable (a : A → C) (b : B → C)

abbrev Joint := {p : A × B // a p.1 = b p.2}
def left (p : Joint a b) := p.val.1
def right (p : Joint a b) := p.val.2

theorem balance (m : Joint a b →₀ k) :
    send a (send (left a b) m) = send b (send (right a b) m) := by
  rw [compose,compose,show a ∘ left a b = b ∘ right a b from funext fun p => p.property]

/-- Choose one partner for each left value. Attach the zero-key-sum
remainder on the right to a reference left value per key. -/
theorem couple (ab : ∀ x, ∃ y, a x = b y) (ba : ∀ y, ∃ x, a x = b y)
    (m : A →₀ k) (n : B →₀ k) (e : send a m = send b n) :
    ∃ z : Joint a b →₀ k, send (left a b) z = m ∧ send (right a b) z = n := by
  choose u hu using ab
  let tag := Set.rangeFactorization b
  have avail : ∀ c : Set.range b, ∃ x, a x = c.val := by
    rintro ⟨_,y,rfl⟩
    exact ba y
  choose v hv using avail
  let l : A → Joint a b := fun x => ⟨(x,u x),hu x⟩
  let r : B → Joint a b := fun y => ⟨(v (tag y),y),hv (tag y)⟩
  let d := n - send u m
  have zero : send tag d = 0 := by
    apply injective (f := fun c : Set.range b => c.val) Subtype.val_injective
    rw [compose,map_zero]
    change send b (n - send u m) = 0
    rw [map_sub,compose,show b ∘ u = a from funext fun x => (hu x).symm,e,sub_self]
  refine ⟨send l m + send r d,?_,?_⟩
  · rw [map_add,compose,compose,identity (left a b ∘ l) (fun _ => rfl)]
    change m + send (v ∘ tag) d = m
    rw [← compose,zero,map_zero,add_zero]
  · rw [map_add,compose,compose,identity (right a b ∘ r) (fun _ => rfl)]
    exact add_sub_cancel _ _

/-- Balance alone may conceal cancellation over an empty partner fibre. -/
theorem couple_iff (m : A →₀ k) (n : B →₀ k) :
    (∃ z : Joint a b →₀ k, send (left a b) z = m ∧ send (right a b) z = n) ↔
    send a m = send b n ∧ (∀ x, m x ≠ 0 → ∃ y, a x = b y) ∧
      (∀ y, n y ≠ 0 → ∃ x, a x = b y) := by
  constructor
  · rintro ⟨z,rfl,rfl⟩
    refine ⟨balance a b z,?_,?_⟩
    · intro x h
      obtain ⟨p,rfl⟩ := supported _ _ _ h
      exact ⟨_,p.property⟩
    · intro y h
      obtain ⟨p,rfl⟩ := supported _ _ _ h
      exact ⟨_,p.property⟩
  rintro ⟨e,l,r⟩
  let P x := ∃ y, a x = b y
  let Q y := ∃ x, a x = b y
  let u : Subtype P → A := Subtype.val
  let v : Subtype Q → B := Subtype.val
  have eq : send (a ∘ u) (m.subtypeDomain P) = send (b ∘ v) (n.subtypeDomain Q) := by
    rw [← compose,← compose,show send u _ = m from trim P m l,
      show send v _ = n from trim Q n r,e]
  obtain ⟨z,f,g⟩ := couple (a ∘ u) (b ∘ v)
    (fun x => by obtain ⟨y,h⟩ := x.property; exact ⟨⟨y,x.val,h⟩,h⟩)
    (fun y => by obtain ⟨x,h⟩ := y.property; exact ⟨⟨x,y.val,h⟩,h⟩) _ _ eq
  let forget : Joint (a ∘ u) (b ∘ v) → Joint a b :=
    fun p => ⟨(p.val.1.val,p.val.2.val),p.property⟩
  refine ⟨send forget z,?_,?_⟩
  · rw [compose]
    change send (u ∘ left (a ∘ u) (b ∘ v)) z = _
    rw [← compose,f]
    exact trim P m l
  · rw [compose]
    change send (v ∘ right (a ∘ u) (b ∘ v)) z = _
    rw [← compose,g]
    exact trim Q n r

end Incidence.Tables
