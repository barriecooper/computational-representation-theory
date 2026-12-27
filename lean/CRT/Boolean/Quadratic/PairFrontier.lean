module

public import CRT.Boolean.Quadratic.PairRestriction
public import CRT.Boolean.Quadratic.PrefixCover

/-! # Unrestricted pair comparisons near scalar saturation

One nonzero output combination predates the final gate. If that prefix is
tight for the combination, the whole prefix flattens by rigidity.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic.Pairs

open Module Submodule

variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]
  {s : ℕ} {S : Space V} {f h : V → F}

omit [Fintype V] in
/-- An optimal common part exists even for a dependent pair. -/
theorem minimum [FiniteDimensional F V] (a : Quad f) (b : Quad h) :
    ∃ g, Quad g ∧ IsLeast {n | Computes true (pair f h) n}
      (cost g + cost (f+g) + cost (h+g)) := by
  classical
  have ex : ∃ n, Computes true (pair f h) n :=
    ⟨_,(budget a b _).mpr ⟨f,a,le_rfl⟩⟩
  obtain ⟨g,c,e⟩ := (budget a b _).mp (Nat.find_spec ex)
  exact ⟨g,c,(budget a b _).mpr ⟨g,c,le_rfl⟩,fun _ k => e.trans (Nat.find_min' ex k)⟩

/-- A second output costing at most one extra product never creates a gap. -/
theorem cheap (a : Quad f) (b : Quad h) (e : cost h ≤ 1)
    (t : Computes false (pair f h) s) : Computes true (pair f h) s := by
  apply within_one a (subset_span ⟨false,rfl⟩) _ t
  have z : Quad (0 : V → F) := by rw [quad_iff]; simp
  have u := covered z .nil (by simp)
  exact (budget a b _).mpr ⟨0,z,by rw [add_zero,add_zero]; omega⟩

private theorem tight (p : Trace false s S) (a : Quad f) (m : pol f ∈ S)
    (e : s ≤ cost f) : Trace true s S := by
  have t : Computes false (fun _ : Unit => f) s := by
    refine ⟨S,p,span_le.mpr ?_⟩
    rintro _ ⟨_,rfl⟩
    exact m
  have d := rank_bound t a (subset_span ⟨(),rfl⟩)
  rw [(scalar a).1] at d
  exact rigid p a m (by omega)

/-- All three scalar prices at least s−1 force a chronological s-gate
solution to have a parallel solution at the same count. -/
theorem last_gate (a : Quad f) (b : Quad h)
    (i : s ≤ cost f + 1) (j : s ≤ cost h + 1) (k : s ≤ cost (f+h) + 1)
    (t : Computes false (pair f h) s) : Computes true (pair f h) s := by
  obtain ⟨A,p,m⟩ := t
  cases p with
  | nil => exact ⟨_,.nil,m⟩
  | @gate n S p x y hx hy flat =>
    obtain ⟨r,l⟩ := reads.mp m
    have split (u : V → F) (w : pol u ∈ push S (x*y)) :
        pol u ∈ S ∨ pol (u+x*y) ∈ S := by
      obtain ⟨v,hv,c,rfl⟩ := (readout _ _ _).mp w
      rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide) c with rfl|rfl
      · left; simpa using hv
      right
      rwa [one_smul,add_assoc,twice,add_zero]
    have q : Trace true n S := by
      rcases split f r with u|u
      · exact tight p a u (by omega)
      rcases split h l with v|v
      · exact tight p b v (by omega)
      exact tight p (a.add b) (pair_recovery u v) (by omega)
    by_cases e : pol (x*y) ∈ additive V
    · have sub : push S (x*y) ≤ additive V := sup_le (bank_low (parallel_iff.mp q))
        ((span_singleton_le_iff_mem _ _).mpr e)
      exact ⟨_,(p.gate x y hx hy flat).flatten (fun _ w => (mem_additive _).mp (sub w)),m⟩
    have old (u : V → F) (c : Quad u) (w : pol u ∈ push S (x*y)) : pol u ∈ S := by
      rcases split u w with d|d
      · exact d
      have v := (additive V).add_mem ((mem_additive _).mpr c) (bank_low (parallel_iff.mp q) d)
      rw [← map_add,← add_assoc,twice,zero_add] at v
      exact (e v).elim
    exact pad ⟨S,q,reads.mpr ⟨old f a r,old h b l⟩⟩ (by omega)

/-- Necessary constraints on every strict separation, in conventional syntax.
Any scalar combination costing s already forces parallelization. -/
theorem gap {I : Type} [Fintype I] {u v : (I → F) → F} (a : Quad u) (b : Quad v)
    (t : XAG.Realizes false (pair u v) s)
    (no : ¬ ∃ n ≤ s, XAG.Realizes true (pair u v) n) :
    cost u < s ∧ cost v < s ∧ cost (u+v) < s ∧
    min (min (cost u) (cost v)) (cost (u+v)) + 2 ≤ s := by
  classical
  rw [XAG.budget_iff] at no
  have p := XAG.exact_iff.mp t
  obtain ⟨A,q,m⟩ := p
  obtain ⟨i,j⟩ := reads.mp m
  have lt (w : (I → F) → F) (c : Quad w) (r : pol w ∈ A) : cost w < s :=
    lt_of_not_ge fun e => no ⟨A,tight q c r e,m⟩
  refine ⟨lt _ a i,lt _ b j,lt _ (a.add b) (by rw [map_add]; exact A.add_mem i j),?_⟩
  by_contra! e
  exact no (last_gate a b (by omega) (by omega) (by omega) ⟨A,q,m⟩)

/-- In conventional XOR–AND syntax a parallel budget is exactly a common
part with three affordable scalar prices. -/
theorem circuit_budget {I : Type} [Fintype I] {u v : (I → F) → F} (a : Quad u) (b : Quad v) :
    (∃ n ≤ s, XAG.Realizes true (pair u v) n) ↔
      ∃ g, Quad g ∧ cost g + cost (u+g) + cost (v+g) ≤ s :=
  XAG.budget_iff.trans (budget a b s)

/-- A parallel construction costing at most two beyond the smallest
scalar price is enough to settle equality at every budget. -/
theorem circuit_comparison {I : Type} [Fintype I] {u v : (I → F) → F} (a : Quad u) (b : Quad v)
    (upper : Computes true (pair u v) (min (min (cost u) (cost v)) (cost (u+v)) + 2)) :
    (∃ n ≤ s, XAG.Realizes false (pair u v) n) ↔
      ∃ n ≤ s, XAG.Realizes true (pair u v) n := by
  constructor
  · rintro ⟨n,le,p⟩
    by_contra no
    have k := (gap a b p (fun ⟨m,l,r⟩ => no ⟨m,l.trans le,r⟩)).2.2.2
    exact no (XAG.budget_iff.mpr (pad upper (k.trans le)))
  rw [XAG.budget_iff,XAG.budget_iff]
  rintro ⟨A,t,m⟩
  exact ⟨A,forget_parallel t,m⟩

end Incidence.BooleanQuadratic.Pairs
