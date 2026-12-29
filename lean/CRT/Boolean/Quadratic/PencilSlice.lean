module

public import CRT.Boolean.Quadratic.GridRows
public import CRT.Boolean.Quadratic.ShortPrice

/-! # A slice retaining every input direction

For a pencil related by a binary order-three map on the dual, choose
one covector per raw pair independently together with all their turns.
The common radical on the resulting translate vanishes.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs
open Module Submodule Orbit

variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {m : ℕ} {D : Set V} {K : Submodule F V} {f h : V → F}

/-- Two quadratic polar maps related by a turn, with the second injective. -/
structure Pencil (a : Quad f) (b : Quad h) (J : Dual F V →ₗ[F] Dual F V) : Prop where
  /-- Binary form of multiplication by a primitive cube root. -/
  rotate : ∀ x, J (J x) = x + J x
  /-- The second polar map is the turn of the first. -/
  link : ∀ x, J (form a x) = form b x
  /-- No direction is silent for the second form. -/
  faithful : Function.Injective (form b)

/-- Choose a translate inside the grid on which the pair sees every
direction. Only one binary linear constraint per grid pair is used. -/
theorem Grid.full {a : Quad f} {b : Quad h} {J : Dual F V →ₗ[F] Dual F V}
    (g : Grid m D K) (p : Pencil a b J) :
    ∃ (U : Submodule F V) (x : V), finrank F V ≤ finrank F U + m ∧
      (∀ y ∈ U, y+x ∈ D) ∧ Essential (pair f h) (slice U x) := by
  classical
  obtain ⟨s,e,_,d,z⟩ := g.present
  obtain ⟨r,c,t⟩ := select p.rotate (show Room J Prod.fst Prod.snd s from
    fun u i => (d u i).trans (finrank_mono (inside J _)))
  obtain ⟨x,k⟩ := z r c
  let A := rows r s
  let U := A.dualCoannihilator
  have u : finrank F A ≤ s.card := rowBound r s
  have v := Subspace.finrank_add_finrank_dualCoannihilator_eq A
  have i := finrank_sup_add_finrank_inf_eq A (A.map J)
  have j := finrank_map_le J A
  change 2*s.card ≤ finrank F ↥(A ⊔ A.map J) at t
  have empty : A ⊓ A.map J = ⊥ := finrank_eq_zero.mp (by omega)
  refine ⟨U,x,by unfold U; omega,fun y hy => k y (fun l hl =>
    (mem_dualCoannihilator _).mp hy _ (row_le.mp (le_refl A) l hl)),?_⟩
  intro w q
  have r1 : form a w ∈ U.dualAnnihilator := by
    apply (mem_dualAnnihilator _).mpr
    intro y hy
    rw [show form a w y = pol (f ∘ slice U x) w ⟨y,hy⟩ from
      (pullback a x U.subtype w ⟨y,hy⟩).symm]
    exact q false _
  have r2 : form b w ∈ U.dualAnnihilator := by
    apply (mem_dualAnnihilator _).mpr
    intro y hy
    rw [show form b w y = pol (h ∘ slice U x) w ⟨y,hy⟩ from
      (pullback b x U.subtype w ⟨y,hy⟩).symm]
    exact q true _
  have eq : U.dualAnnihilator = A := Subspace.dualCoannihilator_dualAnnihilator_eq
  rw [eq] at r1 r2
  have l : form b w ∈ A ⊓ A.map J := ⟨r2,mem_map.mpr ⟨_,r1,p.link w⟩⟩
  rw [empty,mem_bot] at l
  exact Subtype.ext (p.faithful (l.trans (map_zero _).symm))

end Incidence.BooleanQuadratic.Pairs
