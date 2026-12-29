module

public import CRT.Boolean.Quadratic.AxisColour

/-! # The three-plane exception

The common space requires at least three active pairs. Four active pairs
would admit a separating choice. On three, every colour occurs exactly
once and the chosen equations can be made independent on the common space.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs
open Module Submodule Orbit
variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
namespace Axial
variable [DecidableEq (RowPair V)] {s t : Finset (RowPair V)} {Z : Submodule F V} {f h : V → F}

/-- Each scalar sees every input and obeys the common restriction test. -/
def Regular (s : Finset (RowPair V)) (Z : Submodule F V) (f h : V → F) :=
  ∀ c, ∃ a : Quad (scalarAt f h c), Function.Injective (form a) ∧ Compatible s Z (scalarAt f h c)

/-- Ignore coordinates constantly zero on Z. -/
noncomputable def active (s : Finset (RowPair V)) (Z : Submodule F V) : Finset (RowPair V) := by
  classical
  exact s.filter fun i => ¬ (i.1 ∈ Z.dualAnnihilator ∧ i.2 ∈ Z.dualAnnihilator)

omit [FiniteDimensional F V] [DecidableEq (RowPair V)] in
/-- A listed pair is active exactly when at least one row varies on Z. -/
theorem active_iff {i : RowPair V} : i ∈ active s Z ↔
    i ∈ s ∧ ¬ (i.1 ∈ Z.dualAnnihilator ∧ i.2 ∈ Z.dualAnnihilator) := by
  classical
  exact Finset.mem_filter

variable (ind : 2*s.card ≤ finrank F (box s)) (reg : Regular s Z f h)
include ind reg

-- The remaining rows must separate Z if all omitted pairs miss one colour.
private theorem apart {c : Fin 3}
    (drop : ∀ i ∈ active s Z, i ∉ t → Missing s Z (scalarAt f h c) i) :
    Z.dualAnnihilator ⊔ box t = ⊤ := by
  classical
  obtain ⟨a,r,k⟩ := reg c
  have zero : (Z.dualAnnihilator ⊔ box t).dualCoannihilator = ⊥ := by
    rw [dualCoannihilator_sup_eq,Subspace.dualAnnihilator_dualCoannihilator_eq]
    apply eq_bot_iff.mpr
    rintro z ⟨hz,w⟩
    change z = 0
    apply r
    rw [map_zero]
    apply LinearMap.ext
    intro y
    apply omitMissing ind a k hz
    intro i hi
    by_cases e : i.1 z = 0 ∧ i.2 z = 0
    · right; simp [wedge,e]
    exact .inl (drop _ (active_iff.mpr ⟨hi,fun m => e
      ⟨(mem_dualAnnihilator _).mp m.1 z hz,(mem_dualAnnihilator _).mp m.2 z hz⟩⟩)
      fun m => e (silent.mp w _ m))
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq
    (W := Z.dualAnnihilator ⊔ box t),zero,dualAnnihilator_bot]

omit ind reg [DecidableEq (RowPair V)] in
private theorem small (e : Z.dualAnnihilator ⊔ box t = ⊤) :
    finrank F Z ≤ 2*t.card := by
  have l := finrank_sup_add_finrank_inf_eq Z.dualAnnihilator (box t)
  rw [e,finrank_top,Subspace.dual_finrank_eq] at l
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq Z
  have p : finrank F (box t) ≤ 2*t.card := pairBound _ _ _
  omega

variable (d : s.card = 4) (large : 4 ≤ finrank F Z)
include d large

/-- At most four common directions. Three active planes have to use
all colours. The ambient dimension need not be twelve. -/
theorem classify :
    finrank F Z = 4 ∧ 3 ≤ (active s Z).card ∧
    ((active s Z).card = 3 → ∀ c, ∃ i ∈ active s Z, Missing s Z (scalarAt f h c) i) := by
  classical
  let t := active s Z
  have size : t.card ≤ 4 := (Finset.card_le_card
    (show t ⊆ s from fun _ m => (active_iff.mp m).1)).trans d.le
  obtain ⟨a,_⟩ := reg 0
  obtain ⟨b,_⟩ := reg 1
  choose col ok using colour (f := f) (h := h) a b (reg 0).choose_spec.2 (reg 1).choose_spec.2
  have pos : t.Nonempty := by
    by_contra! n
    have q := small (apart ind reg (t := t) (c := 0) fun _ i h => (h i).elim)
    rw [n,Finset.card_empty] at q
    omega
  have one (i) (hi : i ∈ t) : finrank F Z ≤ 2*(t.erase i).card := by
    apply small
    apply apart ind reg (c := col i)
    intro j hj n
    have : j = i := Classical.byContradiction fun e => n (Finset.mem_erase.mpr ⟨e,hj⟩)
    subst j; exact ok _
  obtain ⟨i,hi⟩ := pos
  have bound := one i hi
  have := Finset.card_erase_add_one hi
  have inj (gt : 2*(t.card-2) < finrank F Z) : Set.InjOn col t := by
    intro x hx y hy eq
    by_contra ne
    have l := small (apart ind reg (t := (t.erase x).erase y) (c := col x) (by
      intro j hj n
      by_cases u : j = x
      · subst j; exact ok _
      by_cases v : j = y
      · subst j; rw [eq]; exact ok _
      exact (n (Finset.mem_erase.mpr ⟨v,Finset.mem_erase.mpr ⟨u,hj⟩⟩)).elim))
    have := Finset.card_erase_add_one (show x ∈ t from hx)
    have := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨Ne.symm ne,show y ∈ t from hy⟩)
    omega
  have four : finrank F Z = 4 := by
    by_contra n
    have h := Finset.card_image_iff.mpr (inj (by omega))
    have k := Finset.card_le_univ (t.image col)
    rw [Fintype.card_fin] at k
    omega
  change _ ∧ 3 ≤ t.card ∧ (t.card = 3 → _)
  refine ⟨four,by omega,fun n c => ?_⟩
  have full : t.image col = Finset.univ := Finset.eq_univ_of_card _
    (by rw [Finset.card_image_iff.mpr (inj (by omega)),n,Fintype.card_fin])
  obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp (show c ∈ t.image col by rw [full]; simp)
  exact ⟨x,m,ok x⟩

/-- Independent tests on the active pairs, obtained by contracting the
annihilator of Z before the binary representative theorem. -/
theorem tests :
    ∃ r : RowPair V → Dual F V, (∀ i ∈ s, r i = i.1 ∨ r i = i.2) ∧
      finrank F Z.dualAnnihilator + (active s Z).card ≤
        finrank F ↥(Z.dualAnnihilator ⊔ rows r (active s Z)) := by
  classical
  let t := active s Z
  let P := Z.dualAnnihilator
  let C := fun A : Submodule F (Dual F V) => P ⊔ A
  have law : Grade C 1 := ⟨le_rfl,fun A B => by simp [C,sup_left_comm,sup_assoc],
    fun _ => one_dvd _⟩
  have size : t.card ≤ 4 := (Finset.card_le_card
    (show t ⊆ s from fun _ m => (active_iff.mp m).1)).trans d.le
  have dim : finrank F (Dual F V) = finrank F P + 4 := by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq Z
    have := (classify ind reg d large).1
    rw [Subspace.dual_finrank_eq]
    unfold P
    omega
  have hall : ∀ u ⊆ t, finrank F P + u.card ≤ finrank F (C (box u)) := by
    intro u sub
    have b : P ≤ C (box u) := le_sup_left
    by_cases small : u.card ≤ 1
    · by_cases h : u.Nonempty
      · obtain ⟨i,m⟩ := h
        have lt : P < C (box u) := lt_of_le_not_ge b fun k =>
          (active_iff.mp (sub m)).2 (both_le.mp (le_sup_right.trans k) i m)
        have := Submodule.finrank_lt_finrank_of_lt lt
        omega
      simp [Finset.not_nonempty_iff_eq_empty.mp h]
      exact finrank_mono b
    by_cases eq : u = t
    · subst u
      have e : C (box t) = ⊤ := apart ind reg (c := 0) fun _ m n => (n m).elim
      rw [e,finrank_top]; omega
    obtain ⟨i,m,n⟩ := Finset.not_subset.mp (show ¬ t ⊆ u from fun k => eq (Finset.Subset.antisymm sub k))
    obtain ⟨c,e⟩ := colour (f := f) (h := h) (reg 0).choose (reg 1).choose
      (reg 0).choose_spec.2 (reg 1).choose_spec.2 i
    have all : C (box (t.erase i)) = ⊤ := by
      apply apart ind reg (c := c)
      intro j hj nj
      have : j = i := Classical.byContradiction fun v => nj (Finset.mem_erase.mpr ⟨v,hj⟩)
      subst j; exact e
    let v := t.erase i \ u
    have k : C (box (t.erase i)) ≤ C (box u) ⊔ box v := by
      refine sup_le (le_sup_left.trans le_sup_left) (both_le.mpr ?_)
      intro j hj
      by_cases h : j ∈ u
      · have w := both_le.mp (show box u ≤ C (box u) from le_sup_right) j h
        exact ⟨mem_sup_left w.1,mem_sup_left w.2⟩
      have w := both_le.mp (le_refl (box v)) j (Finset.mem_sdiff.mpr ⟨hj,h⟩)
      exact ⟨mem_sup_right w.1,mem_sup_right w.2⟩
    rw [all] at k
    have l := finrank_mono k
    rw [finrank_top] at l
    have := finrank_sup_add_finrank_inf_eq (C (box u)) (box v)
    have p : finrank F (box v) ≤ 2*v.card := pairBound _ _ _
    have : u ⊆ t.erase i := fun j hj =>
      Finset.mem_erase.mpr ⟨fun q => n (q ▸ hj),sub hj⟩
    have bound := Finset.card_le_card this
    have card : v.card = (t.erase i).card - u.card := Finset.card_sdiff_of_subset this
    have := Finset.card_erase_add_one m
    omega
  have need : Grade.Enough C 1 Prod.fst Prod.snd t 0 (finrank F P) := by
    intro u sub
    simpa only [one_mul,zero_add,add_zero,add_comm,box] using hall u sub
  obtain ⟨r,h,k⟩ := law.choose need
  let v := fun i : RowPair V => if i ∈ t then r i else i.1
  refine ⟨v,fun i _ => ?_,?_⟩
  · by_cases z : i ∈ t
    · simpa only [v,ite_eq_left z] using h i z
    exact .inl (ite_eq_right z)
  have le : rows r t ≤ rows v t := row_le.mpr fun i hi => by
    have a := row_le.mp (le_refl (rows v t)) i hi
    simpa only [v,ite_eq_left hi] using a
  exact le_trans (by simpa only [one_mul,zero_add,add_zero,add_comm] using k) (finrank_mono (law.mono le))

end Axial
end Incidence.BooleanQuadratic.Pairs
