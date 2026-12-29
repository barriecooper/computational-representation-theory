module

public import CRT.Boolean.Quadratic.GridRows
public import CRT.Boolean.Quadratic.PrefixSplit

/-!
# Pinning prescribed rows of an arbitrary ordered circuit

The relation R means equality of all product values so far. On every
fibre, a free readout has the same linear part, independent of the fibre.
The rows record those linear parts at the inputs of each product.
One prescribed row per product can be pinned while keeping every product
constant, even with dependencies among rows.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs
open Module Submodule Orbit
variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private def Level (R : V → V → Prop) (U : Submodule F V) (x : V) :=
  ∀ y ∈ U, ∀ z ∈ U, R (y+x) (z+x)

private def Slope (R : V → V → Prop) (f : V → F) (l : Dual F V) :=
  ∀ y z, R y z → f y + f z = l y + l z

-- If the prescribed slope is already pinned, the other operand can be
-- frozen instead. Otherwise translate to a zero of the prescribed operand.
private theorem pinOne {R : V → V → Prop} {U : Submodule F V} {x : V}
    {f g : V → F} {l r : Dual F V} (p : Level R U x)
    (a : Slope R f l) (b : Slope R g r) :
    ∃ (W : Submodule F V) (t : V), W ≤ U ∧ finrank F U ≤ finrank F W + 1 ∧
      (∀ y ∈ W, l y = 0) ∧ Level (fun y z => R y z ∧ (f*g) y = (f*g) z) W t := by
  have same : ∀ i j : F, i+j=0 → i=j := by decide
  by_cases h : ∀ y ∈ U, l y = 0
  · refine ⟨U ⊓ r.ker,x,inf_le_left,cutDim _ _,fun y m => h y m.1,?_⟩
    intro y hy z hz
    have d := p y hy.1 z hz.1
    have i := a _ _ d
    have j := b _ _ d
    rw [map_add,map_add,h y hy.1,h z hz.1,zero_add,twice] at i
    rw [map_add,map_add,show r y = 0 from hy.2,show r z = 0 from hz.2,zero_add,twice] at j
    exact ⟨d,congrArg₂ (· * ·) (same _ _ i) (same _ _ j)⟩
  push Not at h
  obtain ⟨u,m,n⟩ := h
  have one : l u = 1 := (show ∀ i : F, i ≠ 0 → i = 1 by decide) _ n
  let w := f x • u
  have k : w ∈ U := U.smul_mem _ m
  have vanish (y : V) (hy : y ∈ U ⊓ l.ker) : f (y+(w+x)) = 0 := by
    have i := a _ _ (p (y+w) (U.add_mem hy.1 k) 0 U.zero_mem)
    have e : l w = f x := by unfold w; rw [map_smul,one,smul_eq_mul,mul_one]
    rw [zero_add,map_add,map_add,show l y = 0 from hy.2,zero_add,e,add_assoc,add_assoc,twice,
      add_zero] at i
    exact add_right_cancel (i.trans (zero_add _).symm)
  refine ⟨U ⊓ l.ker,w+x,inf_le_left,cutDim _ _,fun _ h => h.2,?_⟩
  intro y hy z hz
  refine ⟨?_,by rw [Pi.mul_apply,Pi.mul_apply,vanish _ hy,vanish _ hz,zero_mul,zero_mul]⟩
  rw [← add_assoc,← add_assoc]
  exact p _ (U.add_mem hy.1 k) _ (U.add_mem hz.1 k)

-- Fix the readout representatives before choosing which rows to pin.
-- Index in reverse gate order so that the last pair is at zero.
private theorem describe {m : ℕ} {S : Space V} (p : Trace false m S) :
    ∃ (s : Fin m → RowPair V) (R : V → V → Prop),
      (∀ f, pol f ∈ S → ∃ l, Slope R f l) ∧
      (∀ y z, (∀ i, (s i).1 y = (s i).1 z ∧ (s i).2 y = (s i).2 z) → R y z) ∧
      ∀ c : Fin m → Dual F V, (∀ i, c i = (s i).1 ∨ c i = (s i).2) →
        ∃ (U : Submodule F V) (x : V), finrank F V ≤ finrank F U + m ∧
          (∀ i, ∀ y ∈ U, c i y = 0) ∧ Level R U x := by
  classical
  induction p with
  | nil =>
    refine ⟨Fin.elim0,fun _ _ => True,?_,by simp,fun _ _ => ⟨⊤,0,by simp,by simp,by intro; simp⟩⟩
    intro f h
    obtain ⟨l,e⟩ := affine_parts h
    exact ⟨l,fun y z _ => by rw [e y,e z,add_add_add_comm,twice,add_zero]⟩
  | @gate m S _ f g hf hg _ ih =>
    obtain ⟨s,R,raw,eq,pin⟩ := ih
    obtain ⟨l,a⟩ := raw f hf
    obtain ⟨r,b⟩ := raw g hg
    let i : RowPair V := (l,r)
    let T := fun y z => R y z ∧ (f*g) y = (f*g) z
    refine ⟨Fin.cons i s,T,?_,?_,?_⟩
    · intro v h
      obtain ⟨u,k,d,rfl⟩ := (readout _ _ _).mp h
      obtain ⟨j,t⟩ := raw u k
      refine ⟨j,fun y z e => ?_⟩
      simp only [Pi.add_apply,Pi.smul_apply,e.2,add_add_add_comm (u y) _ (u z),twice,
        add_zero,t y z e.1]
    · intro y z h
      have d := eq y z fun j => h j.succ
      have v : l y = l z ∧ r y = r z := h 0
      have e := a y z d
      have k := b y z d
      rw [v.1,twice] at e
      rw [v.2,twice] at k
      have same : ∀ i j : F, i+j=0 → i=j := by decide
      exact ⟨d,congrArg₂ (· * ·) (same _ _ e) (same _ _ k)⟩
    intro c h
    obtain ⟨U,x,d,k,u⟩ := pin (fun j => c j.succ) fun j => h j.succ
    have step : ∃ (W : Submodule F V) (t : V), W ≤ U ∧ finrank F U ≤ finrank F W + 1 ∧
        (∀ y ∈ W, c 0 y = 0) ∧ Level T W t := by
      have opt : c 0 = l ∨ c 0 = r := h 0
      rcases opt with e|e
      · rw [e]; exact pinOne u a b
      rw [e]
      simpa only [mul_comm g f] using pinOne u b a
    obtain ⟨W,t,j,o,v,w⟩ := step
    refine ⟨W,t,by omega,?_,w⟩
    intro q
    refine Fin.cases v (fun z y hy => k z y (j hy)) q

/-- Fix both rows of every gate occurrence before choosing pins. Equal
pairs at distinct reverse indices may receive different choices. -/
theorem indexedPrescriptions {m : ℕ} {S : Space V} (p : Trace false m S)
    (sees : ∀ u : V, (∀ f, pol f ∈ S → ∀ v, pol f u v = 0) → u = 0) :
    ∃ s : Fin m → RowPair V, both (fun i => (s i).1) (fun i => (s i).2) Finset.univ = ⊤ ∧
      ∀ c : Fin m → Dual F V, (∀ i, c i = (s i).1 ∨ c i = (s i).2) →
        ∃ (U : Submodule F V) (x : V), finrank F V ≤ finrank F U + m ∧
          Cleared S U x ∧ rows c Finset.univ ≤ U.dualAnnihilator := by
  classical
  obtain ⟨s,R,raw,eq,pin⟩ := describe p
  let A := both (fun i => (s i).1) (fun i => (s i).2) Finset.univ
  have all : A = ⊤ := by
    have zero : A.dualCoannihilator = ⊥ := by
      apply eq_bot_iff.mpr
      intro u hu
      apply sees
      have same (v : V) : R (u+v) v := by
        apply eq
        intro i
        have t := both_le.mp (le_refl A) i (Finset.mem_univ _)
        have z := (mem_dualCoannihilator _).mp hu
        rw [map_add,map_add,z _ t.1,z _ t.2,zero_add,zero_add]
        exact ⟨rfl,rfl⟩
      intro f h v
      obtain ⟨l,k⟩ := raw f h
      have i := k _ _ (same v)
      have j := k _ _ (same 0)
      rw [map_add,add_assoc,twice,add_zero] at i
      rw [add_zero,map_zero,add_zero] at j
      change f (u+v) + f u + f v + f 0 = 0
      rw [add_right_comm _ (f u),i,add_assoc,j,twice]
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := A),zero]
    simp
  refine ⟨s,all,?_⟩
  intro c choice
  obtain ⟨U,x,n,r,k⟩ := pin c choice
  refine ⟨U,x,n,?_,?_⟩
  · intro f h
    obtain ⟨l,t⟩ := raw f h
    have inc (y : U) : f (y+x) = l y + f x := by
      have z := t _ _ (k y y.property 0 U.zero_mem)
      rw [zero_add,map_add,add_assoc,twice,add_zero] at z
      rw [← z,add_assoc,twice,add_zero]
    rw [show f ∘ slice U x = ⇑(l.comp U.subtype) + fun _ => f x from funext inc,
      map_add,affine_of_linear,const_pol,add_zero]
  exact row_le.mpr fun i h => (mem_dualAnnihilator _).mpr (r i)

/-- Freeze a spanning set of raw pairs before allowing any prescription.
Repeated pairs may share a choice. The charge still counts every gate. -/
theorem prescriptions {m : ℕ} {S : Space V} (p : Trace false m S)
    (sees : ∀ u : V, (∀ f, pol f ∈ S → ∀ v, pol f u v = 0) → u = 0) :
    ∃ s : Finset (RowPair V), both Prod.fst Prod.snd s = ⊤ ∧
      ∀ c : RowPair V → Dual F V, (∀ i ∈ s, c i = i.1 ∨ c i = i.2) →
        ∃ (U : Submodule F V) (x : V), finrank F V ≤ finrank F U + m ∧
          Cleared S U x ∧ rows c s ≤ U.dualAnnihilator := by
  classical
  obtain ⟨s,all,pin⟩ := indexedPrescriptions p sees
  let t := Finset.univ.image s
  have mem (i) : s i ∈ t := Finset.mem_image_of_mem s (Finset.mem_univ i)
  refine ⟨t,top_unique (all.ge.trans (both_le.mpr ?_)),?_⟩
  · exact fun i _ => both_le.mp (le_refl (both Prod.fst Prod.snd t)) _ (mem i)
  intro c h
  obtain ⟨U,x,n,e,k⟩ := pin (c ∘ s) fun i => h _ (mem i)
  refine ⟨U,x,n,e,row_le.mpr ?_⟩
  intro i hi
  obtain ⟨j,m,rfl⟩ := Finset.mem_image.mp hi
  exact row_le.mp k j m

/-- Apply an integral closure law to a jointly essential store. The
chosen slice clears the store and its annihilator has full closure. -/
theorem Orbit.Scale.clear {C : Submodule F (Dual F V) → Submodule F (Dual F V)} {d : ℕ}
    (law : Scale C d) {m : ℕ} {S : Space V} (p : Trace false m S)
    (sees : ∀ u : V, (∀ f, pol f ∈ S → ∀ v, pol f u v = 0) → u = 0) :
    ∃ (U : Submodule F V) (x : V), finrank F V ≤ finrank F U + m ∧
      Cleared S U x ∧ C U.dualAnnihilator = ⊤ := by
  classical
  obtain ⟨s,all,pin⟩ := prescriptions p sees
  obtain ⟨c,choice,spans⟩ := law.spanning all
  obtain ⟨U,x,n,k,sub⟩ := pin c choice
  exact ⟨U,x,n,k,top_unique (spans ▸ law.mono sub)⟩

/-- Any jointly essential store has a clearing slice whose annihilator
and its turn span the dual. There is no independence assumption on gates,
nor any degree restriction on the readouts defining the store. -/
theorem prescribed {m : ℕ} {S : Space V} (p : Trace false m S)
    {J : Dual F V →ₗ[F] Dual F V} (rot : ∀ x, J (J x) = x + J x)
    (sees : ∀ u : V, (∀ f, pol f ∈ S → ∀ v, pol f u v = 0) → u = 0) :
    ∃ (U : Submodule F V) (x : V), finrank F V ≤ finrank F U + m ∧
      Cleared S U x ∧ hull J U.dualAnnihilator = ⊤ := by
  exact (Orbit.binary rot).clear p sees

end Incidence.BooleanQuadratic.Pairs
