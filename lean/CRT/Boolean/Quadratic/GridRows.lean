module

public import CRT.Boolean.Quadratic.OrbitChoice

/-! # Independent raw rows of a cleared prefix

Every grid presents two new rows per step, even on subfamilies.
Any choice of one row per pair gives a translated slice in the region.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs
open Module Submodule Orbit
variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {m : ℕ} {K : Submodule F V} {D : Set V}

/-- Index a raw pair by the two linear parts of its affine operands. -/
abbrev RowPair (V : Type) [AddCommGroup V] [Module F V] := Dual F V × Dual F V

private theorem growRows {p : RowPair V} {s : Finset (RowPair V)}
    (h : ∀ x ∈ K, ∀ i ∈ s, i.1 x = 0 ∧ i.2 x = 0)
    {a b : V} (ha : a ∈ K) (hb : b ∈ K)
    (ea : p.1 a = 1 ∧ p.2 a = 0) (eb : p.1 b = 0 ∧ p.2 b = 1)
    (size : ∀ t : Finset (RowPair V), t ⊆ s → 2*t.card ≤ finrank F (both Prod.fst Prod.snd t))
    [DecidableEq (RowPair V)] :
    ∀ t : Finset (RowPair V), t ⊆ insert p s → 2*t.card ≤ finrank F (both Prod.fst Prod.snd t) := by
  intro t sub
  by_cases m : p ∈ t
  · let u := t.erase p
    have z : u ⊆ s := fun i hi => (Finset.mem_insert.mp (sub (Finset.mem_erase.mp hi).2)).resolve_left
      (Finset.mem_erase.mp hi).1
    let A := both Prod.fst Prod.snd u
    have test (x : V) (hx : x ∈ K) : A ≤ (LinearMap.applyₗ x : Dual F V →ₗ[F] F).ker :=
      both_le.mpr fun i hi => h x hx i (z hi)
    have n : p.1 ∉ A := fun e => one_ne_zero (ea.1.symm.trans (LinearMap.mem_ker.mp (test a ha e)))
    have j : p.2 ∉ A ⊔ F ∙ p.1 := by
      have w : A ⊔ F ∙ p.1 ≤ (LinearMap.applyₗ b : Dual F V →ₗ[F] F).ker :=
        sup_le (test b hb) ((span_singleton_le_iff_mem _ _).mpr eb.1)
      exact fun e => one_ne_zero (eb.2.symm.trans (LinearMap.mem_ker.mp (w e)))
    have r := both_le.mp (le_refl (both Prod.fst Prod.snd t))
    have v := grow n j (both_le.mpr fun i hi => r i (Finset.mem_erase.mp hi).2) (r p m).1 (r p m).2
    have c : u.card+1 = t.card := Finset.card_erase_add_one m
    have d : 2*u.card ≤ finrank F A := size u z
    omega
  exact size t fun i hi => (Finset.mem_insert.mp (sub hi)).resolve_left (by rintro rfl; contradiction)

/-- Pin either operand at zero or their sum at one. All three choices
use the same region and include the actual affine offsets. -/
theorem Grid.presentThree (g : Grid m D K) :
    ∃ s : Finset (RowPair V), s.card = m ∧
      (∀ x ∈ K, ∀ i ∈ s, i.1 x = 0 ∧ i.2 x = 0) ∧
      (∀ t : Finset (RowPair V), t ⊆ s → 2*t.card ≤ finrank F (both Prod.fst Prod.snd t)) ∧
      ∀ f : RowPair V → Dual F V, (∀ i ∈ s, f i = i.1 ∨ f i = i.2 ∨ f i = i.1 + i.2) →
        ∃ x, ∀ y, (∀ i ∈ s, f i y = 0) → y+x ∈ D := by
  classical
  induction g with
  | nil =>
    refine ⟨∅,rfl,by simp,?_,fun _ _ => ⟨0,fun _ _ => trivial⟩⟩
    intro t ht
    simp [Finset.subset_empty.mp ht]
  | @add m D K g l r c d a b ha hb ea eb ih =>
    obtain ⟨s,j,h,v,z⟩ := ih
    let p : RowPair V := (l,r)
    have n : p ∉ s := fun e => one_ne_zero (ea.1.symm.trans (h a ha p e).1)
    refine ⟨insert p s,by rw [Finset.card_insert_of_notMem n,j],?_,
      growRows (p := p) h ha hb ea eb v,?_⟩
    · intro x hx i hi
      rcases Finset.mem_insert.mp hi with rfl|t
      · exact ⟨hx.1.2,hx.2⟩
      exact h x hx.1.1 i t
    intro f hf
    obtain ⟨x,k⟩ := z f fun i hi => hf _ (Finset.mem_insert_of_mem hi)
    let t : F := if f p = l ∨ f p = r then 0 else 1
    let u := (l x+c) • a + (r x+d+t) • b
    have i : u ∈ K := K.add_mem (K.smul_mem _ ha) (K.smul_mem _ hb)
    have left : l (x+u)+c = 0 := by simp [u,ea,eb,← add_assoc,twice]
    have right : r (x+u)+d = t := by
      simp only [u,map_add,map_smul,ea,eb,mul_zero,smul_eq_mul,zero_add,mul_one]
      generalize r x = v
      revert v
      exact (show ∀ d t v : F, v+(v+d+t)+d=t by decide) d t
    refine ⟨x+u,?_⟩
    intro y hy
    refine ⟨by rw [← add_assoc]; exact g.stable _ (k y fun i hi =>
      hy i (Finset.mem_insert_of_mem hi)) u i,?_⟩
    have e := hy p (Finset.mem_insert_self _ _)
    rcases hf p (Finset.mem_insert_self _ _) with q|q|q
    · rw [q] at e
      change l y = 0 at e
      rw [map_add,e,zero_add,left,zero_mul]
    · rw [q] at e
      change r y = 0 at e
      have z : t = 0 := ite_eq_left (.inr q)
      rw [map_add r,e,zero_add,right,z,mul_zero]
    rw [q] at e
    change l y + r y = 0 at e
    have z : t = 1 := by
      apply ite_eq_right
      rw [q]
      change ¬ (l+r = l ∨ l+r = r)
      rintro (w|w)
      · have := DFunLike.congr_fun w b
        simp [eb] at this
      have := DFunLike.congr_fun w a
      simp [ea] at this
    rw [map_add,map_add r,add_assoc,add_assoc (r y),left,right,z]
    exact (show ∀ v w : F, v+w=0 → (v+0)*(w+1)=0 by decide) _ _ e

/-- All subsets have full binary row rank. The final clause constructs
the offset of any selected slice, so constants never cost gates. -/
theorem Grid.present (g : Grid m D K) :
    ∃ s : Finset (RowPair V), s.card = m ∧
      (∀ x ∈ K, ∀ i ∈ s, i.1 x = 0 ∧ i.2 x = 0) ∧
      (∀ t : Finset (RowPair V), t ⊆ s → 2*t.card ≤ finrank F (both Prod.fst Prod.snd t)) ∧
      ∀ f : RowPair V → Dual F V, (∀ i ∈ s, f i = i.1 ∨ f i = i.2) →
        ∃ x, ∀ y, (∀ i ∈ s, f i y = 0) → y+x ∈ D := by
  obtain ⟨s,n,h,r,k⟩ := g.presentThree
  exact ⟨s,n,h,r,fun f e => k f fun i m => (e i m).imp_right Or.inl⟩

end Incidence.BooleanQuadratic.Pairs
