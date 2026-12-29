module

public import CRT.Boolean.Quadratic.ActivePlanes

/-! # Strict price loss on the common slice

An outside direction whose polar kills the slice prevents a full
codimension drop. Choose one slice exhibiting such witnesses for all
three scalars whenever no choice separates the common tail space.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs
open Module Submodule Orbit
variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
namespace Axial
variable [DecidableEq (RowPair V)] {s t : Finset (RowPair V)} {Z : Submodule F V} {f h : V → F}

omit [DecidableEq (RowPair V)] [FiniteDimensional F V] in
private theorem formZero {E : Type} [AddCommGroup E] [Module F E]
    {q : E → F} {a : Quad q} {z : E} (e : form a z = 0) (y : E) : pol q z y = 0 :=
  DFunLike.congr_fun e y

omit [DecidableEq (RowPair V)] in
/-- If the polar preimage of the annihilator protrudes outside W,
a nonsingular scalar loses strictly less than the codimension. -/
theorem strictLoss (a : Quad f) (inj : Function.Injective (form a))
    (W : Submodule F V) (x z : V) (out : z ∉ W) (zero : ∀ y ∈ W, pol f z y = 0) :
    cost f + finrank F W < cost (f ∘ slice W x) + finrank F V := by
  let L := (form a).comp W.subtype
  let R := (form (sliceQuad a W x)).ker
  have sub : R.map L < W.dualAnnihilator := by
    apply lt_of_le_not_ge
    · rintro _ ⟨u,m,rfl⟩
      refine (mem_dualAnnihilator _).mpr fun y hy => ?_
      have e : form (sliceQuad a W x) u = 0 := LinearMap.mem_ker.mp m
      have j : pol (f ∘ slice W x) u ⟨y,hy⟩ = 0 := formZero e ⟨y,hy⟩
      change pol f u y = 0
      exact (pullback a x W.subtype u ⟨y,hy⟩).symm.trans j
    intro le
    obtain ⟨u,_,e⟩ := le (show form a z ∈ W.dualAnnihilator from
      (mem_dualAnnihilator _).mpr zero)
    have eq : (u : V) = z := inj e
    exact out (eq ▸ u.property)
  have l := Submodule.finrank_lt_finrank_of_lt sub
  have r := (equivMapOfInjective L (inj.comp W.subtype_injective) R).finrank_eq
  have k := (form (sliceQuad a W x)).finrank_range_add_finrank_ker
  have d := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have i := (scalar a).1
  have j := (scalar (sliceQuad a W x)).1
  rw [polarRank,LinearMap.finrank_range_of_inj inj] at i
  rw [polarRank] at j
  unfold R at r l
  omega

omit [DecidableEq (RowPair V)] [FiniteDimensional F V] in
private theorem vanishes {r : RowPair V → Dual F V} {z : V} :
    z ∈ (rows r t).dualCoannihilator ↔ ∀ i ∈ t, r i z = 0 := by
  rw [mem_dualCoannihilator]
  change (rows r t ≤ (LinearMap.applyₗ z : Dual F V →ₗ[F] F).ker) ↔ _
  exact row_le

private theorem detects {r : RowPair V → Dual F V}
    (rank : finrank F Z.dualAnnihilator + t.card ≤
      finrank F ↥(Z.dualAnnihilator ⊔ rows r t)) {i} (m : i ∈ t) :
    ∃ z ∈ Z, (∀ j ∈ t.erase i, r j z = 0) ∧ r i z ≠ 0 := by
  let P := Z.dualAnnihilator
  let Q := rows r (t.erase i)
  by_contra! n
  have e : r i ∈ P ⊔ Q := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := P ⊔ Q),
      dualCoannihilator_sup_eq,mem_dualAnnihilator]
    unfold P
    rw [Subspace.dualAnnihilator_dualCoannihilator_eq]
    exact fun z hz => n z hz.1 (vanishes.mp hz.2)
  have k : P ⊔ rows r t ≤ P ⊔ Q := by
    refine sup_le le_sup_left (row_le.mpr fun j hj => ?_)
    by_cases u : j = i
    · rwa [u]
    exact mem_sup_right (row_le.mp (le_refl Q) j (Finset.mem_erase.mpr ⟨u,hj⟩))
  have l := rank.trans (finrank_mono k)
  have := finrank_sup_add_finrank_inf_eq P Q
  have b : finrank F Q ≤ (t.erase i).card := rowBound r _
  have := Finset.card_erase_add_one m
  unfold P at *
  omega

/-- A common obstruction on four planes forces one simultaneous
strict-loss slice. The rows here use just the two original options. -/
theorem strictTests (ind : 2*s.card ≤ finrank F (box s)) (reg : Regular s Z f h)
    (d : s.card = 4) (large : 4 ≤ finrank F Z)
    (hit : ∀ r : RowPair V → Dual F V, (∀ i ∈ s, r i = i.1 ∨ r i = i.2) →
      ∃ z ∈ Z, z ∈ (rows r s).dualCoannihilator ∧ z ≠ 0) :
    ∃ r : RowPair V → Dual F V, (∀ i ∈ s, r i = i.1 ∨ r i = i.2) ∧
      ∀ x c, let W := (rows r s).dualCoannihilator
             cost (scalarAt f h c) + finrank F W <
               cost (scalarAt f h c ∘ slice W x) + finrank F V := by
  let t := active s Z
  have sub : t ⊆ s := fun _ m => (active_iff.mp m).1
  obtain ⟨sz,lo,all⟩ := classify ind reg d large
  obtain ⟨r,hr,k⟩ := tests ind reg d large
  have three : t.card = 3 := by
    have := Finset.card_le_card sub
    change 3 ≤ t.card at lo
    by_contra e
    have four : t.card = 4 := by omega
    have top : Z.dualAnnihilator ⊔ rows r t = ⊤ := by
      apply eq_top_of_finrank_eq
      have := (Z.dualAnnihilator ⊔ rows r t : Submodule F (Dual F V)).finrank_le
      have := Subspace.finrank_add_finrank_dualAnnihilator_eq Z
      have := Subspace.dual_finrank_eq (K := F) (V := V)
      unfold t at *
      omega
    obtain ⟨z,hz,hv,n⟩ := hit r hr
    apply n
    have m : z ∈ (Z.dualAnnihilator ⊔ rows r t).dualCoannihilator := by
      rw [dualCoannihilator_sup_eq,Subspace.dualAnnihilator_dualCoannihilator_eq]
      exact ⟨hz,vanishes.mpr fun j hj => vanishes.mp hv _ (sub hj)⟩
    simpa [top] using m
  refine ⟨r,hr,fun x c => ?_⟩
  obtain ⟨a,inj,compat⟩ := reg c
  obtain ⟨i,m,miss⟩ := all three c
  obtain ⟨z,hz,u,v⟩ := detects k m
  refine strictLoss a inj _ x z (fun e => v (vanishes.mp e i (sub m))) ?_
  intro y hy
  apply omitMissing ind a compat hz
  intro j hj
  by_cases e : j = i
  · subst j; exact .inl miss
  right
  by_cases n : j ∈ t
  · have p := u j (Finset.mem_erase.mpr ⟨e,n⟩)
    have q := vanishes.mp hy j hj
    rcases hr j hj with w|w <;> rw [w] at p q <;> simp [wedge,p,q]
  have p : j.1 ∈ Z.dualAnnihilator ∧ j.2 ∈ Z.dualAnnihilator :=
    Classical.byContradiction fun w => n (active_iff.mpr ⟨hj,w⟩)
  simp [wedge,(mem_dualAnnihilator _).mp p.1 z hz,(mem_dualAnnihilator _).mp p.2 z hz]

end Axial
end Incidence.BooleanQuadratic.Pairs
