module

public import CRT.Boolean.Quadratic.PolarOverlap

/-! # Surviving chains and the price of a long orbit

`sweep` grows the annihilator by successive turns. `gain` bounds each
increment by the first. When a recurrence permits an inverse turn,
`chainBound` recovers the entire last increment in the first intersection.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs.PolarTurn
open Module Submodule Orbit
variable {E : Type} [AddCommGroup E] [Module F E]

/-- Span of the initial rows and their first k turns. -/
def sweep (J : E →ₗ[F] E) : ℕ → Submodule F E → Submodule F E
  | 0, A => A
  | k+1, A => A ⊔ (sweep J k A).map J

private theorem base (J : E →ₗ[F] E) (k : ℕ) (A : Submodule F E) :
    A ≤ sweep J k A := by
  cases k
  · exact le_rfl
  exact le_sup_left

/-- Later increments cannot exceed the first. Dually each step of the
descending chain loses at most the first loss of directions. -/
theorem gain [FiniteDimensional F E] (J : E →ₗ[F] E) (k : ℕ) (A : Submodule F E) :
    finrank F (sweep J (k+1) A) + finrank F ↥(A ⊓ A.map J) ≤
      finrank F A + finrank F (sweep J k A) := by
  have := finrank_mono (inf_le_inf_left A (map_mono (f := J) (base J k A)))
  have := finrank_map_le J (sweep J k A)
  have := finrank_sup_add_finrank_inf_eq A ((sweep J k A).map J)
  rw [sweep]
  omega

/-- If a row through its kth turn stays in A, its predecessor lies
in A too. A monic degree k+1 recurrence with constant one suffices. -/
def Returns (J : E →ₗ[F] E) (k : ℕ) :=
  ∀ (A : Submodule F E) (x : E), (∀ i ≤ k, J^[i] x ∈ A) → x ∈ A.map J

variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {f h : V → F} {a : Quad f} {b : Quad h} {J : Dual F V →ₗ[F] Dual F V}
  {U : Submodule F V} (p : PolarTurn a b J)

omit [FiniteDimensional F V] in
private theorem start {k : ℕ} {x : V}
    (hx : x ∈ (sweep J k U.dualAnnihilator).dualCoannihilator) : x ∈ U := by
  have e : x ∈ U.dualAnnihilator.dualCoannihilator :=
    (mem_dualCoannihilator _).mpr fun l m =>
      (mem_dualCoannihilator _).mp hx _ (base J k _ m)
  simpa using e

include p
private theorem advance {k : ℕ} {x y : V} (e : form a y = form b x)
    (hx : x ∈ (sweep J (k+1) U.dualAnnihilator).dualCoannihilator) :
    y ∈ (sweep J k U.dualAnnihilator).dualCoannihilator := by
  apply (mem_dualCoannihilator _).mpr
  intro l m
  rw [← p.swap e]
  exact (mem_dualCoannihilator _).mp hx _ (mem_sup_right (mem_map_of_mem m))

-- Isotropy gives one more polar row than the number of survived turns.
private theorem stays (i : U.map (form a) ≤ U.dualAnnihilator)
    (j : U.map (form b) ≤ U.dualAnnihilator)
    {k : ℕ} {x : V} (hx : x ∈ (sweep J k U.dualAnnihilator).dualCoannihilator) :
    ∀ l ≤ k+1, J^[l] (form a x) ∈ U.dualAnnihilator := by
  induction k generalizing x with
  | zero =>
    intro l le
    rcases (show l = 0 ∨ l = 1 by omega) with rfl|rfl
    · exact i (mem_map_of_mem (start hx))
    rw [Function.iterate_one,p.link]
    exact j (mem_map_of_mem (start hx))
  | succ k ih =>
    intro l le
    cases l with
    | zero => exact i (mem_map_of_mem (start hx))
    | succ l =>
      obtain ⟨y,e⟩ := p.onto (form b x)
      rw [Function.iterate_succ_apply,p.link,← e]
      exact ih (p.advance e hx) l (by omega)

/-- If k+1 turns suffice and the turn returns, the directions surviving
k turns can also be counted inside the first intersection. This saves
one whole step in the bound. -/
theorem chainBound {k : ℕ} (pos : 1 ≤ k) (back : Returns J (k+1))
    (full : sweep J (k+1) U.dualAnnihilator = ⊤)
    (i : U.map (form a) ≤ U.dualAnnihilator)
    (j : U.map (form b) ≤ U.dualAnnihilator) :
    finrank F U + k * finrank F U ≤ k * finrank F U.dualAnnihilator := by
  let A := U.dualAnnihilator
  let D := (sweep J k A).dualCoannihilator
  let B := D.map (form a)
  let C := U.map (form b)
  have sub : B ⊔ C ≤ A ⊓ A.map J := by
    apply sup_le
    · rintro _ ⟨x,m,rfl⟩
      exact ⟨i (mem_map_of_mem (start m)),back _ _ (p.stays i j m)⟩
    rintro _ ⟨x,m,rfl⟩
    exact ⟨j (mem_map_of_mem m),mem_map.mpr ⟨_,i (mem_map_of_mem m),p.link x⟩⟩
  have dis : B ⊓ C = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨x,m,rfl⟩,y,n,e⟩
    have zero (l : Dual F V) : l y = 0 := by
      have h : l ∈ sweep J (k+1) A := by rw [show sweep J (k+1) A = ⊤ from full]; trivial
      obtain ⟨u,t,_,⟨v,w,rfl⟩,rfl⟩ := mem_sup.mp h
      rw [LinearMap.add_apply,p.swap e.symm,(mem_dualAnnihilator _).mp t _ n,
        (mem_dualCoannihilator _).mp m _ w,zero_add]
    rw [← e,(Module.forall_dual_apply_eq_zero_iff F y).mp zero,map_zero]
    exact zero_mem _
  have z := finrank_sup_add_finrank_inf_eq B C
  rw [dis,finrank_bot] at z
  have g : finrank F D = finrank F B := (equivMapOfInjective (form a) p.first D).finrank_eq
  have h : finrank F U = finrank F C := (equivMapOfInjective (form b) p.second U).finrank_eq
  have := finrank_mono sub
  have bound (l : ℕ) (hl : 1 ≤ l) :
      finrank F (sweep J l A) + finrank F D + l * finrank F U ≤
        finrank F A + l * finrank F A := by
    induction l with
    | zero => omega
    | succ l ih =>
      have inc := gain J l A
      rw [Nat.succ_mul,Nat.succ_mul]
      by_cases v : l = 0
      · subst l
        rw [show finrank F (sweep J 0 A) = finrank F A from rfl] at inc
        simp only [Nat.zero_mul]
        omega
      have := ih (by omega)
      omega
  have dim : finrank F (sweep J k A) + finrank F D = finrank F V :=
    Subspace.finrank_add_finrank_dualCoannihilator_eq _
  have d : finrank F U + finrank F A = finrank F V :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have := bound k pos
  change _ ≤ k * finrank F A
  omega

/-- A usable circuit bound from integral ranks and a recurrence.
For k+1 turns it gives (2k+1)s ≥ (k+1)n on every shared ordered trace. -/
theorem chainPrice {k d s : ℕ} (pos : 1 ≤ k) (back : Returns J (k+1))
    (law : Scale (sweep J (k+1)) d) (t : Computes false (pair f h) s) :
    (k+1) * finrank F V ≤ (2*k+1)*s := by
  obtain ⟨S,z,read⟩ := t
  obtain ⟨i,j⟩ := reads.mp read
  obtain ⟨U,x,sz,c,full⟩ := law.clear z (by
    intro u e
    apply p.first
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
  have bound := p.chainBound pos back full (iso f a i) (iso h b j)
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have := Nat.mul_le_mul_left k sz
  have := Nat.mul_le_mul_left k (show finrank F U.dualAnnihilator ≤ s by omega)
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_assoc] at *
  omega

end Incidence.BooleanQuadratic.Pairs.PolarTurn
