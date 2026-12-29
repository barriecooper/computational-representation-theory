module

public import CRT.Boolean.Quadratic.CubicPrice

/-! # Extending cubic prescriptions and reading equality

The extension test counts indexed raw options. The equality theorem
applies to any successful clearing, including one that needed fallback
pins. It makes no independence assumption on the prescribed rows.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs.Cubic
open Module Submodule Orbit PolarTurn
variable {E I : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  {J : E →ₗ[F] E}

private theorem bound (R : Submodule F E) : finrank F (closure J R) ≤ 3*finrank F R := by
  have := finrank_sup_add_finrank_inf_eq (hull J R) ((R.map J).map J)
  have := finrank_sup_add_finrank_inf_eq R (R.map J)
  have := finrank_map_le J R
  have := finrank_map_le J (R.map J)
  unfold closure hull at *
  omega

/-- An exact binary rank criterion after fixing P. Repeated pairs can
have distinct indices. This is a choice of rows, with no affine levels. -/
theorem extension [DecidableEq I] (rot : Relation J) (P : Submodule F E)
    (a b : I → E) (s : Finset I) :
    (∃ r : I → E, (∀ i ∈ s, r i = a i ∨ r i = b i) ∧
      closure J (P ⊔ rows r s) = ⊤) ↔
    ∀ t ⊆ s, finrank F E ≤ finrank F (closure J (P ⊔ both a b t)) + 3*(s \ t).card := by
  have law := scale rot
  constructor
  · rintro ⟨r,h,e⟩ t sub
    let Q := P ⊔ both a b t
    let R := rows r (s \ t)
    have k : P ⊔ rows r s ≤ Q ⊔ R := by
      refine sup_le (le_sup_left.trans le_sup_left) (row_le.mpr fun i hi => ?_)
      by_cases m : i ∈ t
      · have w := both_le.mp (show both a b t ≤ Q from le_sup_right) i m
        exact mem_sup_left ((h _ hi).elim (fun u => u.symm ▸ w.1) (fun u => u.symm ▸ w.2))
      exact mem_sup_right (row_le.mp (le_refl R) _ (Finset.mem_sdiff.mpr ⟨hi,m⟩))
    have l := law.mono k
    rw [e,law.join] at l
    have i := finrank_mono l
    rw [finrank_top] at i
    have := finrank_sup_add_finrank_inf_eq (closure J Q) (closure J R)
    have := bound (J := J) R
    have j : finrank F R ≤ (s \ t).card := rowBound _ _
    change _ ≤ finrank F (closure J Q) + _
    omega
  intro test
  let C := fun A => closure J (P ⊔ A)
  have grade : Grade C 3 := by
    refine ⟨by decide,fun A B => ?_,fun A => law.units _⟩
    unfold C
    rw [← law.join]
    simp [sup_assoc,sup_left_comm]
  obtain ⟨n,dim⟩ := law.units ⊤
  rw [top_unique (law.incl ⊤),finrank_top] at dim
  have r : Grade.Enough C 3 a b s s.card n := by
    intro t sub
    have k := test t sub
    rw [Finset.card_sdiff_of_subset sub] at k
    have := Finset.card_le_card sub
    unfold C
    omega
  obtain ⟨f,c,u⟩ := grade.choose r
  exact ⟨f,c,eq_top_of_finrank_eq (by
    have := (C (rows f s)).finrank_le
    change finrank F (C (rows f s)) = _
    omega)⟩

variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {f h : V → F} {a : Quad f} {b : Quad h}
  {L : Dual F V →ₗ[F] Dual F V} {U : Submodule F V}

/-- At the two-thirds price, every full-closure clearing spends the
whole budget and fills the intersection by a direct sum. -/
theorem exhaustion {S : Space V} {x : V} {j : ℕ} (rot : Relation L)
    (p : PolarTurn a b L) (n : finrank F V = 6*j)
    (cost : finrank F V ≤ finrank F U + 4*j)
    (read : required (pair f h) ≤ S) (clear : Cleared S U x)
    (full : closure L U.dualAnnihilator = ⊤) :
    finrank F U = 2*j ∧ finrank F U.dualAnnihilator = 4*j ∧
      (survivors L U).map (form a) ⊓ U.map (form b) = ⊥ ∧
      (survivors L U).map (form a) ⊔ U.map (form b) =
        U.dualAnnihilator ⊓ U.dualAnnihilator.map L := by
  obtain ⟨i,k⟩ := reads.mp read
  have iso (v : V → F) (q : Quad v) (m : pol v ∈ S) :
      U.map (form q) ≤ U.dualAnnihilator := by
    rintro _ ⟨y,t,rfl⟩
    apply (mem_dualAnnihilator _).mpr
    intro w r
    change pol v y w = 0
    rw [← show pol (v ∘ slice U x) ⟨y,t⟩ ⟨w,r⟩ = pol v y w from
      pullback q x U.subtype ⟨y,t⟩ ⟨w,r⟩,clear v m]
    rfl
  have u := iso f a i
  have v := iso h b k
  have := third rot p.link p.first full u v
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have dis := p.disjoint full
  refine ⟨by omega,by omega,dis,?_⟩
  apply Submodule.eq_of_le_of_finrank_le
  · apply sup_le
    · rintro _ ⟨y,t,rfl⟩
      have m := u (mem_map_of_mem (PolarTurn.inside (J := L) t))
      have hy : form b y ∈ U.map (form a) :=
        ((p.overlap U).le (mem_map_of_mem t)).1
      obtain ⟨z,hz,e⟩ := hy
      have r : L (form b y) ∈ U.dualAnnihilator := by
        rw [← e,p.link]
        exact v (mem_map_of_mem hz)
      refine ⟨m,mem_map.mpr ⟨_,add_mem m r,?_⟩⟩
      rw [← p.link y,map_add,rot,add_left_comm,twice,add_zero]
    rintro _ ⟨y,t,rfl⟩
    exact ⟨v (mem_map_of_mem t),mem_map.mpr ⟨_,u (mem_map_of_mem t),p.link y⟩⟩
  have l := finrank_sup_add_finrank_inf_eq ((survivors L U).map (form a)) (U.map (form b))
  rw [dis,finrank_bot] at l
  have d := finrank_sup_add_finrank_inf_eq U.dualAnnihilator (U.dualAnnihilator.map L)
  have e := Subspace.finrank_add_finrank_dualCoannihilator_eq (hull L U.dualAnnihilator)
  have := finrank_map_le L U.dualAnnihilator
  have := (equivMapOfInjective (form a) p.first (survivors L U)).finrank_eq
  have := (equivMapOfInjective (form b) p.second U).finrank_eq
  unfold survivors hull at *
  omega

/-- One fixed indexed presentation works simultaneously for every
spanning prescription. The selected rows need only be contained in
the actual annihilator. Equality holds for the latter. -/
theorem simultaneous {S : Space V} {j : ℕ} (rot : Relation L)
    (p : PolarTurn a b L) (n : finrank F V = 6*j)
    (tr : Trace false (4*j) S) (read : required (pair f h) ≤ S) :
    ∃ s : Fin (4*j) → RowPair V,
      both (fun i => (s i).1) (fun i => (s i).2) Finset.univ = ⊤ ∧
      ∀ c : Fin (4*j) → Dual F V, (∀ i, c i = (s i).1 ∨ c i = (s i).2) →
        closure L (rows c Finset.univ) = ⊤ →
        ∃ (U : Submodule F V) (x : V), Cleared S U x ∧
          rows c Finset.univ ≤ U.dualAnnihilator ∧ finrank F U = 2*j ∧
          finrank F U.dualAnnihilator = 4*j ∧
          (survivors L U).map (form a) ⊓ U.map (form b) = ⊥ ∧
          (survivors L U).map (form a) ⊔ U.map (form b) =
            U.dualAnnihilator ⊓ U.dualAnnihilator.map L := by
  obtain ⟨s,e,pin⟩ := indexedPrescriptions tr (by
    intro u h
    apply p.first
    rw [map_zero]
    exact LinearMap.ext (h f (reads.mp read).1))
  refine ⟨s,e,fun c h full => ?_⟩
  obtain ⟨U,x,d,k,r⟩ := pin c h
  exact ⟨U,x,k,r,exhaustion rot p n d read k (top_unique (full.ge.trans ((scale rot).mono r)))⟩

end Incidence.BooleanQuadratic.Pairs.Cubic
