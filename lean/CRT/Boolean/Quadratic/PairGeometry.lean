module

public import CRT.Boolean.Quadratic.Polarization

/-! # Changing coordinates while protecting a quadratic output

An adapted complement is governed by a dimension comparison. Protecting every
complement instead requires containment. The relevant coordinates for a
quadratic truth table are the rows of its polar map.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic.Pairs

open Module Submodule

section
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
  {U B D : Submodule K E}

private theorem outside (a b : Submodule K E) (ha : ¬ B ≤ a) (hb : ¬ B ≤ b) :
    ∃ x ∈ B, x ∉ a ∧ x ∉ b := by
  obtain ⟨x,hx,ax⟩ := Set.not_subset.mp (show ¬ (B : Set E) ⊆ a from ha)
  obtain ⟨y,hy,by'⟩ := Set.not_subset.mp (show ¬ (B : Set E) ⊆ b from hb)
  by_cases ay : y ∈ a
  · by_cases bx : x ∈ b
    · exact ⟨x+y,B.add_mem hx hy,fun e => ax ((a.add_mem_iff_left ay).mp e),
        fun e => by' ((b.add_mem_iff_right bx).mp e)⟩
    exact ⟨x,hx,ax,bx⟩
  exact ⟨y,hy,ay,by'⟩

/-- Every complement in B avoids D exactly when the intersection is already in U. -/
theorem every_complement (u : U ≤ B) :
    (∀ W, Disjoint U W → U ⊔ W = B → Disjoint D W) ↔ D ⊓ B ≤ U := by
  constructor
  · intro h x hx
    by_contra n
    have d : Disjoint U (K ∙ x) := disjoint_span_singleton.mpr (fun e => (n e).elim)
    obtain ⟨Z,dz,eq⟩ := IsModularLattice.exists_disjoint_and_sup_eq
      (sup_le u ((span_singleton_le_iff_mem _ _).mpr hx.2) : U ⊔ K ∙ x ≤ B)
    have k := h _ (d.disjoint_sup_right_of_disjoint_sup_left dz) (by rwa [← sup_assoc])
    have z := disjoint_def.mp k x hx.1 (mem_sup_left (mem_span_singleton_self x))
    exact n (z.symm ▸ U.zero_mem)
  intro h W d e
  have w : W ≤ B := e ▸ le_sup_right
  exact disjoint_def.mpr fun x a b => disjoint_def.mp d x (h ⟨a,w b⟩) b

variable [FiniteDimensional K E]

private theorem size {A W : Submodule K E} (d : Disjoint A W) :
    finrank K ↥(A ⊔ W) = finrank K A + finrank K W := by
  have e := finrank_sup_add_finrank_inf_eq A W
  rw [disjoint_iff.mp d] at e
  simpa using e

/-- A single complement avoiding D exists iff the protected intersection
fits inside U in dimension. No inclusion of that intersection is needed. -/
theorem adapted_complement (u : U ≤ B) :
    (∃ W, Disjoint U W ∧ U ⊔ W = B ∧ Disjoint D W) ↔
      finrank K ↥(D ⊓ B) ≤ finrank K U := by
  classical
  let A := D ⊓ B
  constructor
  · rintro ⟨W,d,e,k⟩
    have w : W ≤ B := e ▸ le_sup_right
    have r := finrank_mono (sup_le (show A ≤ B from inf_le_right) w)
    rw [size (k.mono_left inf_le_left)] at r
    have z := size d
    rw [e] at z
    omega
  intro h
  let P (n : ℕ) := ∃ W : Submodule K E, W ≤ B ∧ Disjoint U W ∧ Disjoint A W ∧ finrank K W = n
  obtain ⟨W,w,d,k,r⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (finrank K B))
    ⟨⊥,bot_le,by simp,by simp,by simp⟩
  refine ⟨W,d,?_,disjoint_def.mpr fun x a b => disjoint_def.mp k x ⟨a,w b⟩ b⟩
  by_contra ne
  have lt : finrank K ↥(U ⊔ W) < finrank K B :=
    lt_of_not_ge fun ge => ne (eq_of_le_of_finrank_le (sup_le u w) ge)
  have lt' : finrank K ↥(A ⊔ W) < finrank K B := by
    rw [size k]
    rw [size d] at lt
    exact lt_of_le_of_lt (Nat.add_le_add_right h _) lt
  obtain ⟨x,hx,ax,bx⟩ := outside _ _ (B := B)
    (fun e => lt.not_ge (finrank_mono e)) (fun e => lt'.not_ge (finrank_mono e))
  have sub : W ⊔ K ∙ x ≤ B := sup_le w ((span_singleton_le_iff_mem _ _).mpr hx)
  refine Nat.findGreatest_is_greatest (r ▸ ?_ : Nat.findGreatest P (finrank K B) <
      finrank K ↥(W ⊔ K ∙ x)) (finrank_mono sub) ⟨_,sub,
    d.disjoint_sup_right_of_disjoint_sup_left (disjoint_span_singleton.mpr (fun e => (ax e).elim)),
    k.disjoint_sup_right_of_disjoint_sup_left (disjoint_span_singleton.mpr (fun e => (bx e).elim)),rfl⟩
  rw [finrank_sup_span_singleton (show x ∉ W from fun e => ax (mem_sup_right e))]
  omega

end

variable {V : Type} [AddCommGroup V] [Module F V] {f : V → F}

/-- A displacement invisible to the polar image changes the truth function
by a constant. Exact preservation additionally requires that constant to vanish. -/
theorem invisible (h : Quad f) (v : V) :
    v ∈ (form h).range.dualCoannihilator ↔ ∀ x, f (x+v) = f x + (f v + f 0) := by
  rw [mem_dualCoannihilator]
  have eq (x : V) : form h x v = 0 ↔ f (x+v) = f x + (f v + f 0) :=
    (show ∀ a b c d : F, a+b+c+d = 0 ↔ a = b+(c+d) by decide) _ _ _ _
  constructor
  · exact fun k x => (eq x).mp (k _ ⟨x,rfl⟩)
  rintro k _ ⟨x,rfl⟩
  exact (eq x).mpr (k x)

/-- A linear change moving each input only in invisible directions preserves
the polar table. The values themselves can change by an affine correction. -/
theorem protect (a : Quad f) (L : V →ₗ[F] V)
    (e : ∀ x, L x + x ∈ (form a).range.dualCoannihilator) :
    pol (fun x => f (L x)) = pol f := by
  have fix (x y : V) : pol f x (L y) = pol f x y := by
    have h := (mem_dualCoannihilator _).mp (e y) (form a x) ⟨x,rfl⟩
    rw [map_add] at h
    exact (show ∀ u v : F, u+v = 0 → u = v by decide) _ _ h
  funext x y
  have t := pullback a 0 L x y
  simp only [add_zero] at t
  rw [t,fix,symm_pol f (L x),fix,symm_pol]

/-- Adding a proposed common part preserves the image after adjoining
its rows. Intersections before taking this quotient can change. -/
theorem joint_image {g : V → F} (a : Quad f) (b : Quad g) :
    (form (a.add b)).range ⊔ (form b).range = (form a).range ⊔ (form b).range := by
  have row (x : V) : form (a.add b) x = form a x + form b x := by
    ext y
    change pol (f+g) x y = pol f x y + pol g x y
    rw [map_add]; rfl
  apply le_antisymm <;> apply sup_le _ le_sup_right
  · rintro _ ⟨x,rfl⟩
    exact mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,(row x).symm⟩
  rintro _ ⟨x,rfl⟩
  exact mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,by rw [row,add_assoc,twice,add_zero]⟩

end Incidence.BooleanQuadratic.Pairs
