module

public import CRT.Boolean.Quadratic.GridRows
public import CRT.Boolean.Quadratic.CommonTail

/-! # Local colours of simultaneous restrictions

On a single binary plane a bilinear pairing supported on the local
determinant is zero or that determinant. Thus some scalar combination
is absent on each plane. Independence lets us delete all such tests.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs
open Module Submodule Orbit
variable {V : Type} [AddCommGroup V] [Module F V]
namespace Axial
variable {s : Finset (RowPair V)} {Z : Submodule F V} {f h : V → F}

/-- Both rows of every listed plane. -/
abbrev box (s : Finset (RowPair V)) := both Prod.fst Prod.snd s

/-- The two outputs and their sum. -/
def scalarAt (f h : V → F) : Fin 3 → V → F := ![f,h,f+h]

/-- If every local determinant vanishes, some choice of grid lines
contains both directions, so a common quiet direction pairs to zero. -/
def Compatible (s : Finset (RowPair V)) (Z : Submodule F V) (f : V → F) :=
  ∀ z ∈ Z, ∀ y, (∀ i ∈ s, wedge i.1 i.2 z y = 0) → pol f z y = 0

/-- Directions confined to the indicated pair, allowing untested pins. -/
def axis [DecidableEq (RowPair V)] (s : Finset (RowPair V)) (i : RowPair V) :=
  (box (s.erase i)).dualCoannihilator

/-- This scalar does not pair Z with this axis. -/
def Missing [DecidableEq (RowPair V)] (s : Finset (RowPair V)) (Z : Submodule F V)
    (f : V → F) (i : RowPair V) := ∀ z ∈ Z, ∀ y ∈ axis s i, pol f z y = 0

/-- Testing every row is equivalent to killing their span. -/
theorem silent {y : V} :
    y ∈ (box s).dualCoannihilator ↔ ∀ i ∈ s, i.1 y = 0 ∧ i.2 y = 0 := by
  rw [mem_dualCoannihilator]
  change (box s ≤ (LinearMap.applyₗ y : Dual F V →ₗ[F] F).ker) ↔ _
  exact both_le

-- The union of two proper linear kernels never covers a space.
private theorem eitherZero {A : Type} [AddCommGroup A] [Module F A] (U : Submodule F A)
    (p q : A → F) (a : ∀ x y, p (x+y) = p x + p y) (b : ∀ x y, q (x+y) = q x + q y)
    (k : ∀ x ∈ U, p x = 0 ∨ q x = 0) :
    (∀ x ∈ U, p x = 0) ∨ ∀ x ∈ U, q x = 0 := by
  by_contra! e
  obtain ⟨⟨x,i,j⟩,y,l,m⟩ := e
  have t := k _ (U.add_mem i l)
  rw [a,b,(k x i).resolve_left j,(k y l).resolve_right m,add_zero,zero_add] at t
  exact m (t.resolve_left j)

variable [DecidableEq (RowPair V)]

private theorem coefficient (a : Quad f) (k : Compatible s Z f) (i : RowPair V) :
    Missing s Z f i ∨ ∀ z ∈ Z, ∀ y ∈ axis s i, pol f z y = wedge i.1 i.2 z y := by
  let d := form (quad_mul i.1 i.2)
  have ev (z y : V) : d z y = wedge i.1 i.2 z y := congrFun (congrFun (pol_mul _ _) z) y
  let p := form a
  let q := p + d
  have point (z) (hz : z ∈ Z) :
      (∀ y ∈ axis s i, p z y = 0) ∨ ∀ y ∈ axis s i, q z y = 0 := by
    apply eitherZero _ _ _ (map_add _) (map_add _)
    intro y hy
    by_cases e : p z y = 0
    · exact Or.inl e
    have n : d z y ≠ 0 := by
      intro l
      apply e
      apply k z hz
      intro j hj
      by_cases t : j = i
      · subst j; exact (ev z y).symm.trans l
      obtain ⟨r,u⟩ := silent.mp hy j (Finset.mem_erase.mpr ⟨t,hj⟩)
      simp [wedge,r,u]
    exact .inr ((show ∀ u v : F, u ≠ 0 → v ≠ 0 → u+v=0 by decide) _ _ e n)
  by_cases m : Missing s Z f i
  · exact Or.inl m
  right
  unfold Missing at m
  push Not at m
  obtain ⟨w,hw,v,hv,r⟩ := m
  have zero := (point w hw).resolve_left (fun b => r (b v hv))
  intro z hz y hy
  have t : q z y = 0 := by
    rcases point z hz with b|b
    · have n := (point (z+w) (Z.add_mem hz hw)).resolve_left (fun j => r (by
        have := j v hv
        rw [map_add,LinearMap.add_apply,b v hv,zero_add] at this
        exact this))
      have := n y hy
      rwa [map_add,LinearMap.add_apply,zero y hy,add_zero] at this
    exact b y hy
  rw [← ev]
  exact (show ∀ u v : F, u+v=0 → u=v by decide) _ _ t

/-- One colour per pair, chosen once for the entire common space. -/
theorem colour (a : Quad f) (b : Quad h) (k : Compatible s Z f) (l : Compatible s Z h)
    (i : RowPair V) : ∃ c, Missing s Z (scalarAt f h c) i := by
  rcases coefficient a k i with r|r
  · exact ⟨0,r⟩
  rcases coefficient b l i with t|t
  · exact ⟨1,t⟩
  refine ⟨2,fun z hz y hy => ?_⟩
  change pol (f+h) z y = 0
  rw [map_add,Pi.add_apply,Pi.add_apply,r z hz y hy,t z hz y hy,twice]

variable [FiniteDimensional F V]

/-- Independent binary planes allow any one coordinate to be split off. -/
private theorem splitAxis (ind : 2*s.card ≤ finrank F (box s)) {i} (hi : i ∈ s) (y : V) :
    ∃ u ∈ axis s i, ∃ v : V, (i.1 v = 0 ∧ i.2 v = 0) ∧ u+v = y := by
  let P := box (s.erase i)
  let Q := box {i}
  have le : box s ≤ P ⊔ Q := by
    apply both_le.mpr
    intro j hj
    by_cases t : j = i
    · subst j
      have z := both_le.mp (le_refl Q) i (by simp)
      exact ⟨mem_sup_right z.1,mem_sup_right z.2⟩
    have z := both_le.mp (le_refl P) j (Finset.mem_erase.mpr ⟨t,hj⟩)
    exact ⟨mem_sup_left z.1,mem_sup_left z.2⟩
  have dis : P ⊓ Q = ⊥ := by
    have := ind.trans (finrank_mono le)
    have := finrank_sup_add_finrank_inf_eq P Q
    have p : finrank F P ≤ 2*(s.erase i).card := pairBound _ _ _
    have q : finrank F Q ≤ 2 := (pairBound _ _ _).trans (by simp)
    have := Finset.card_erase_add_one hi
    exact finrank_eq_zero.mp (by omega)
  have m : y ∈ P.dualCoannihilator ⊔ Q.dualCoannihilator := by
    rw [← Subspace.dualCoannihilator_inf,dis]
    simp
  obtain ⟨u,h,v,k,r⟩ := mem_sup.mp m
  exact ⟨u,h,v,silent.mp k i (by simp),r⟩

/-- Tests of missing colours can all be omitted, even for different
reasons at different coordinates. -/
theorem omitMissing (ind : 2*s.card ≤ finrank F (box s)) (a : Quad f)
    (k : Compatible s Z f) {z y} (hz : z ∈ Z)
    (ok : ∀ i ∈ s, Missing s Z f i ∨ wedge i.1 i.2 z y = 0) : pol f z y = 0 := by
  suffices ∀ t : Finset (RowPair V), t ⊆ s → (∀ i ∈ t, Missing s Z f i) →
      ∀ y, (∀ i ∈ s, i ∉ t → wedge i.1 i.2 z y = 0) → form a z y = 0 by
    classical
    exact this (s.filter (Missing s Z f)) (Finset.filter_subset _ _)
      (fun _ m => (Finset.mem_filter.mp m).2) y fun i hi n =>
        (ok i hi).resolve_left fun h => n (Finset.mem_filter.mpr ⟨hi,h⟩)
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ _ y h => k z hz y fun i m => h i m (by simp)
  | @insert i t n ih =>
    intro sub miss y m
    obtain ⟨hi,d⟩ := Finset.insert_subset_iff.mp sub
    obtain ⟨u,h,v,⟨l,r⟩,rfl⟩ := splitAxis ind hi y
    have e : form a z u = 0 := miss i (by simp) z hz u h
    rw [map_add,e,zero_add]
    apply ih d (fun j j' => miss j (Finset.mem_insert_of_mem j'))
    intro j hj nt
    by_cases t : j = i
    · subst j; simp [wedge,l,r]
    obtain ⟨p,q⟩ := silent.mp h j (Finset.mem_erase.mpr ⟨t,hj⟩)
    simpa only [wedge,map_add,p,q,zero_add] using m j hj (by simp [t,nt])

end Axial
end Incidence.BooleanQuadratic.Pairs
