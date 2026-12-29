module

public import CRT.Boolean.Quadratic.PrefixSplit

/-! # Charging the three scalar losses on one short slice

Transport the entire continuation once, including all high wires.
Every restricted scalar price loses at most the codimension. At two
gates of slack this brings the last-gate rigidity test into range.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs
open Module Submodule

variable {V : Type} [AddCommGroup V] [Module F V] {U : Submodule F V} {x : V}
  {S T : Space V} {f h : V → F} {s : ℕ}

/-- After clearing the prefix the same suffix realizes all sliced outputs. -/
theorem Tail.clear (p : Tail S s T) (e : Cleared S U x) :
    ∃ A : Space U, Trace false s A ∧ ∀ f, pol f ∈ T → pol (f ∘ slice U x) ∈ A := by
  induction p with
  | nil => exact ⟨⊥,.nil,e⟩
  | gate _ f g a b ih =>
    obtain ⟨A,t,i⟩ := ih
    refine ⟨_,t.gate _ _ (i _ a) (i _ b) (by simp),?_⟩
    intro v m
    obtain ⟨u,j,c,rfl⟩ := (readout _ _ _).mp m
    exact (readout _ _ _).mpr ⟨_,i _ j,c,rfl⟩

/-- Affine slices preserve the quadratic degree bound. -/
theorem sliceQuad (a : Quad f) (U : Submodule F V) (x : V) :
    Quad (f ∘ slice U x) := by
  rw [quad_iff]
  intro v y z
  have eq (i j : U) : pol (f ∘ slice U x) i j = pol f i j := pullback a x U.subtype i j
  rw [eq,eq,eq,Submodule.coe_add,(quad_iff _).mp a]

variable [FiniteDimensional F V]

/-- Price drops by at most the codimension, including translated slices. -/
theorem slicePrice (a : Quad f) (U : Submodule F V) (x : V) :
    cost f + finrank F U ≤ cost (f ∘ slice U x) + finrank F V := by
  obtain ⟨A,w,m⟩ := (scalar (sliceQuad a U x)).2
  obtain ⟨E,d,k⟩ := (parallel_iff.mpr w).restrict
  have e := (equivMapOfInjective U.subtype U.subtype_injective E).finrank_eq
  have z := isotropic_rank a (E.map U.subtype) (by
    intro y hy v hv
    obtain ⟨u,i,rfl⟩ := mem_map.mp hy
    obtain ⟨w,j,rfl⟩ := mem_map.mp hv
    rw [← pullback a x U.subtype]
    exact k _ m u i w j)
  rw [(scalar a).1] at z
  omega

/-- With s ≥ 4 gates left, a four-gate prefix cannot clear in three
cuts when all three original scalar prices are at least s+2. -/
theorem rejectShort [Fintype V] (a : Quad f) (b : Quad h) (r : 4 ≤ s)
    (i : s+2 ≤ cost f) (j : s+2 ≤ cost h) (k : s+2 ≤ cost (f+h))
    (p : Tail S s T) (read : required (pair f h) ≤ T) : ¬ Short S 4 := by
  rintro ⟨U,x,d,e⟩
  classical
  obtain ⟨A,t,z⟩ := p.clear e
  obtain ⟨u,v⟩ := reads.mp read
  have m : Computes false (pair (f ∘ slice U x) (h ∘ slice U x)) s :=
    ⟨A,t,reads.mpr ⟨z _ u,z _ v⟩⟩
  have c := slicePrice a U x
  have g := slicePrice b U x
  have l := slicePrice (a.add b) U x
  rw [show (f+h) ∘ slice U x = f ∘ slice U x + h ∘ slice U x from rfl] at l
  have q := sliceQuad a U x
  have w := sliceQuad b U x
  have := perimeter q w (last_gate q w (by omega) (by omega) (by omega) m)
  omega

end Incidence.BooleanQuadratic.Pairs
