module

public import CRT.Boolean.Quadratic.PolarOverlap

/-! # A two-thirds lower bound for cubic pencils

`third` counts polar images in the intersection of two row spaces.
The extra term from surviving directions cancels the rank deficiency
of their sum. Apply `price` to an arbitrary chronological realization.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs.Cubic
open Module Submodule Orbit PolarTurn
variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {f h : V → F} {a : Quad f} {b : Quad h}
  {J : Dual F V →ₗ[F] Dual F V} {U : Submodule F V}
  (rot : Relation J) (link : ∀ x, J (form a x) = form b x) (inj : Function.Injective (form a))
include rot link inj

/-- A jointly isotropic direction space whose annihilator spans through
two turns has dimension at most a third of the input dimension. -/
theorem third (full : closure J U.dualAnnihilator = ⊤)
    (i : U.map (form a) ≤ U.dualAnnihilator)
    (j : U.map (form b) ≤ U.dualAnnihilator) :
    3 * finrank F U ≤ finrank F V := by
  have p : PolarTurn a b J := ⟨inj,fun _ _ e => inj (injective rot (by rw [link,link,e])),link⟩
  let A := U.dualAnnihilator
  let E := survivors J U
  let B := E.map (form a)
  let C := U.map (form b)
  have sub : B ⊔ C ≤ A ⊓ A.map J := by
    apply sup_le
    · rintro _ ⟨x,m,rfl⟩
      have k : form a x ∈ A := i (mem_map_of_mem (PolarTurn.inside m))
      have l : form b x ∈ U.map (form a) :=
        ((p.overlap U).le (mem_map_of_mem m)).1
      obtain ⟨y,n,e⟩ := l
      have t : J (J (form a x)) ∈ A := by
        rw [link,← e,link]
        exact j (mem_map_of_mem n)
      -- The inverse turn is I + J². Both summands vanish on U.
      refine ⟨k,mem_map.mpr ⟨_,A.add_mem k t,?_⟩⟩
      rw [map_add,rot,add_left_comm,twice,add_zero]
    rintro _ ⟨x,m,rfl⟩
    exact ⟨j (mem_map_of_mem m),mem_map.mpr ⟨_,i (mem_map_of_mem m),link x⟩⟩
  have z := finrank_sup_add_finrank_inf_eq B C
  rw [show B ⊓ C = ⊥ from p.disjoint full,finrank_bot] at z
  have dim := Subspace.finrank_add_finrank_dualCoannihilator_eq (hull J A)
  change finrank F ↥(A ⊔ A.map J) + finrank F E = finrank F V at dim
  have := finrank_sup_add_finrank_inf_eq A (A.map J)
  have := finrank_map_le J A
  have := finrank_mono sub
  have d : finrank F U + finrank F A = finrank F V :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have g : finrank F E = finrank F B := (equivMapOfInjective (form a) p.first E).finrank_eq
  have h' : finrank F U = finrank F C := (equivMapOfInjective (form b) p.second U).finrank_eq
  omega

/-- Every circuit pays for at least two thirds of the input dimension.
No conditions on intermediate degrees or on the chosen gate expressions. -/
theorem price {s : ℕ} (t : Computes false (pair f h) s) :
    2 * finrank F V ≤ 3*s := by
  obtain ⟨S,z,read⟩ := t
  obtain ⟨i,j⟩ := reads.mp read
  obtain ⟨U,x,d,c,full⟩ := Cubic.prescribed rot z (by
    intro u e
    apply inj
    rw [map_zero]
    exact LinearMap.ext (e f i))
  have iso (v : V → F) (q : Quad v) (k : pol v ∈ S) :
      U.map (form q) ≤ U.dualAnnihilator := by
    rintro _ ⟨y,m,rfl⟩
    apply (mem_dualAnnihilator _).mpr
    intro w n
    change pol v y w = 0
    rw [← show pol (v ∘ slice U x) ⟨y,m⟩ ⟨w,n⟩ = pol v y w from
      pullback q x U.subtype ⟨y,m⟩ ⟨w,n⟩,c v k]
    rfl
  have := third rot link inj full (iso f a i) (iso h b j)
  omega

end Incidence.BooleanQuadratic.Pairs.Cubic
