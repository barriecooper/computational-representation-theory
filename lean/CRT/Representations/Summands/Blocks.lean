module

public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Finite resolutions of the identity by invariant summands

To split a representation one needs a projection commuting with every marked operator. An
arbitrary vector space complement may fail this test. The inclusion and retraction maps
retain enough information to assemble the identity and later count repeated types.
-/

@[expose] public section
noncomputable section

namespace Incidence.Summands
open LinearMap Module

/-- A finite-dimensional complex space with a family of endomorphisms. The index set labels
observations. There is no requirement that the operators commute. -/
structure Rep (I : Type) where
  V : Type
  [add : AddCommGroup V]
  [modV : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  act : I → End ℂ V

attribute [instance] Rep.add Rep.modV Rep.finite

variable {I : Type} {X Y Z : Rep I}

/-- Linear maps that respect each marked action separately. Testing just the sum of the actions
could conceal a mismatch between labels. -/
def Hom (X Y : Rep I) : Submodule ℂ (X.V →ₗ[ℂ] Y.V) where
  carrier := {f | ∀ i x, f (X.act i x) = Y.act i (f x)}
  zero_mem' := by intro i x; simp
  add_mem' := by intro a b ha hb i x; simp [ha i x,hb i x]
  smul_mem' := by intro c a ha i x; simp [ha i x]

theorem chain {f : X.V →ₗ[ℂ] Y.V} {g : Y.V →ₗ[ℂ] Z.V}
    (hg : g ∈ Hom Y Z) (hf : f ∈ Hom X Y) : g.comp f ∈ Hom X Z := by
  intro i x
  rw [comp_apply, hf i x,hg i,comp_apply]

def Stable (X : Rep I) (p : Submodule ℂ X.V) := ∀ i x, x ∈ p → X.act i x ∈ p

abbrev part {p : Submodule ℂ X.V} (h : Stable X p) : Rep I :=
  ⟨p,fun i => (X.act i).restrict (h i)⟩

theorem stable_ker {f : End ℂ X.V} (h : f ∈ Hom X X) : Stable X (ker f) := by
  intro i x hx
  rw [mem_ker,h i,mem_ker.mp hx,map_zero]

theorem stable_range {f : End ℂ X.V} (h : f ∈ Hom X X) : Stable X (range f) := by
  rintro i _ ⟨x,rfl⟩
  exact ⟨_,h i x⟩

/-- A nonzero representation with no decomposition into two nonzero stable complements. This
permits proper invariant subspaces that have no invariant complement. -/
def Indecomp (X : Rep I) := Nontrivial X.V ∧
  ∀ p q, Stable X p → Stable X q → IsCompl p q → p = ⊥ ∨ q = ⊥

variable {p q : Submodule ℂ X.V}

theorem proj_map (a : Stable X p) (b : Stable X q) (c : IsCompl p q) :
    p.projectionOnto q c ∈ Hom X (part a) := by
  intro i x
  have e := Submodule.projection_add_projection_eq_self c x
  let u := p.projectionOnto q c x
  let v := q.projectionOnto p c.symm x
  have h : (u : X.V) + v = x := e
  change p.projectionOnto q c (X.act i x) = (X.act i).restrict (a i) u
  rw [← h] -- avoid rewriting the coordinates inside u
  rw [map_add,map_add,Submodule.projectionOnto_apply_of_mem_left c (a i _ u.2),
    Submodule.projectionOnto_apply_of_mem_right c (b i _ v.2),add_zero]
  rfl

/-- On a nonzero object, indecomposability can be tested inside the commuting algebra. A
nontrivial idempotent separates its invariant image from its invariant kernel. -/
theorem idempotents (nz : Nontrivial X.V) : Indecomp X ↔
    ∀ f ∈ Hom X X, IsIdempotentElem f → f = 0 ∨ f = 1 := by
  constructor
  · intro H f hf e
    rcases H.2 _ _ (stable_range hf) (stable_ker hf) (IsIdempotentElem.isCompl e) with h|h
    · exact .inl (range_eq_bot.mp h)
    · right
      ext x
      apply ker_eq_bot.mp h
      exact DFunLike.congr_fun (show f * f = f from e) x
  · intro H
    refine ⟨nz,?_⟩
    intro p q a b c
    have m : p.projection q c ∈ Hom X X :=
      chain (show p.subtype ∈ Hom (part a) X from fun _ _ => rfl) (proj_map a b c)
    have e : IsIdempotentElem (p.projection q c) := by
      ext x
      exact Submodule.projection_apply_left c (p.projectionOnto q c x)
    rcases H _ m e with h|h
    · left
      apply eq_bot_iff.mpr
      intro x hx
      have u := Submodule.projection_apply_left c ⟨x,hx⟩
      rw [h] at u
      exact u.symm
    · right
      apply eq_bot_iff.mpr
      intro x hx
      have u := Submodule.projection_apply_right c ⟨x,hx⟩
      rw [h] at u
      exact u

/-- Coordinates in a finite direct sum. The empty index is allowed. -/
structure Blocks (X : Rep I) (J : Type) [Fintype J] where
  obj : J → Rep I
  inc : ∀ j, (obj j).V →ₗ[ℂ] X.V
  out : ∀ j, X.V →ₗ[ℂ] (obj j).V
  into : ∀ j, inc j ∈ Hom (obj j) X
  onto : ∀ j, out j ∈ Hom X (obj j)
  diag : ∀ j x, out j (inc j x) = x
  off : ∀ j k, j ≠ k → ∀ x, out j (inc k x) = 0
  total : ∀ x, ∑ j, inc j (out j x) = x

def Blocks.join {J K : Type} [Fintype J] [Fintype K]
    {a : Stable X p} {b : Stable X q} (c : IsCompl p q)
    (A : Blocks (part a) J) (B : Blocks (part b) K) : Blocks X (J ⊕ K) where
  obj := Sum.elim A.obj B.obj
  inc
    | .inl j => p.subtype.comp (A.inc j)
    | .inr k => q.subtype.comp (B.inc k)
  out
    | .inl j => (A.out j).comp (p.projectionOnto q c)
    | .inr k => (B.out k).comp (q.projectionOnto p c.symm)
  into := by
    rintro (j|k)
    · exact chain (show p.subtype ∈ Hom (part a) X from fun _ _ => rfl) (A.into j)
    · exact chain (show q.subtype ∈ Hom (part b) X from fun _ _ => rfl) (B.into k)
  onto := by
    rintro (j|k)
    · exact chain (A.onto j) (proj_map a b c)
    · exact chain (B.onto k) (proj_map b a c.symm)
  diag := by
    rintro (j|k) x
    · exact (congrArg (A.out j) (Submodule.projectionOnto_apply_left c (A.inc j x))).trans (A.diag _ _)
    · exact (congrArg (B.out k) (Submodule.projectionOnto_apply_left c.symm (B.inc k x))).trans (B.diag _ _)
  off := by
    rintro (j|k) (l|m) h x
    · exact (congrArg (A.out j) (Submodule.projectionOnto_apply_left c (A.inc l x))).trans
        (A.off _ _ (fun e => h (congrArg Sum.inl e)) _)
    · exact (congrArg (A.out j) (Submodule.projectionOnto_apply_right c (B.inc m x))).trans (map_zero _)
    · exact (congrArg (B.out k) (Submodule.projectionOnto_apply_right c.symm (A.inc l x))).trans (map_zero _)
    · exact (congrArg (B.out k) (Submodule.projectionOnto_apply_left c.symm (B.inc m x))).trans
        (B.off _ _ (fun e => h (congrArg Sum.inr e)) _)
  total := by
    intro x
    rw [Fintype.sum_sum_type]
    change (∑ j, p.subtype (A.inc j (A.out j (p.projectionOnto q c x)))) +
      (∑ k, q.subtype (B.inc k (B.out k (q.projectionOnto p c.symm x)))) = x
    rw [← map_sum,← map_sum,A.total,B.total]
    exact Submodule.projection_add_projection_eq_self c x

/-- Existence of a finite splitting into indecomposables. The zero space may use the empty
splitting. This supplies no preferred basis or algorithmic cost. -/
theorem decompose (X : Rep I) :
    ∃ (J : Type) (_ : Fintype J) (A : Blocks X J), ∀ j, Indecomp (A.obj j) := by
  classical
  by_cases nz : Nontrivial X.V
  · by_cases h : Indecomp X
    · exact ⟨Unit,inferInstance,⟨fun _ => X,fun _ => .id,fun _ => .id,fun _ _ _ => rfl,
        fun _ _ _ => rfl,fun _ _ => rfl,by simp,by simp⟩,fun _ => h⟩
    unfold Indecomp at h
    push Not at h
    obtain ⟨p,q,a,b,c,hp,hq⟩ := h nz
    have lp : p ≠ ⊤ := fun e => hq (by simpa [e] using c.inf_eq_bot)
    have lq : q ≠ ⊤ := fun e => hp (by simpa [e] using c.inf_eq_bot)
    obtain ⟨J,t,A,u⟩ := decompose (part a)
    obtain ⟨K,r,B,v⟩ := decompose (part b)
    exact ⟨_,inferInstance,A.join c B,by rintro (j|k); exact u j; exact v k⟩
  · have := not_nontrivial_iff_subsingleton.mp nz
    exact ⟨Empty,inferInstance,⟨fun _ => X,fun _ => .id,fun _ => .id,by simp,by simp,
      by simp,by simp,fun _ => Subsingleton.elim _ _⟩,by simp⟩
termination_by finrank ℂ X.V
decreasing_by
  · exact Submodule.finrank_lt lp
  · exact Submodule.finrank_lt lq

end Incidence.Summands
