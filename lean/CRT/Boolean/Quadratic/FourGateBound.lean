module

public import CRT.Boolean.Quadratic.StrictSlice

/-! # Four prefix gates and three nonsingular scalar outputs

For even dimension at least twelve the two extra gates above scalar
price are impossible. No polynomial identity on a relative turn is used.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs
open Module Submodule Orbit
variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
open Axial
variable {f h : V → F} {s k : ℕ}

omit [FiniteDimensional F V] in
private theorem line (i : RowPair V) {z y : V} (e : wedge i.1 i.2 z y = 0) :
    ∃ l : Dual F V, (l = i.1 ∨ l = i.2 ∨ l = i.1+i.2) ∧ l z = 0 ∧ l y = 0 := by
  have bit : ∀ a b c d : F, a*d+c*b=0 →
      (a=0 ∧ c=0) ∨ (b=0 ∧ d=0) ∨ (a+b=0 ∧ c+d=0) := by decide
  rcases bit (i.1 z) (i.2 z) (i.1 y) (i.2 y) e with r|r|r
  · exact ⟨_,.inl rfl,r⟩
  · exact ⟨_,.inr (.inl rfl),r⟩
  exact ⟨_,.inr (.inr rfl),r⟩

private theorem faithfulCost (a : Quad f) (n : finrank F V = 2*s+4)
    (i : s+2 ≤ cost f) : Function.Injective (form a) := by
  have r := (scalar a).1
  rw [polarRank] at r
  have := (form a).finrank_range_add_finrank_ker
  exact LinearMap.ker_eq_bot.mp (finrank_eq_zero.mp (by omega))

/-- A full-price binary pencil on 2s+4 pins with s ≥ 4 cannot use
just s+4 ordered products, even with arbitrary higher-degree feedback. -/
theorem fourGateBound [Fintype V] (a : Quad f) (b : Quad h)
    (n : finrank F V = 2*s+4) (m : 4 ≤ s)
    (i : s+2 ≤ cost f) (j : s+2 ≤ cost h) (l : s+2 ≤ cost (f+h))
    (t : Computes false (pair f h) k) : s+5 ≤ k := by
  classical
  by_contra! small
  obtain ⟨T,p,read⟩ := pad t (show k ≤ 4+s by omega)
  obtain ⟨S,pre,tail⟩ := cut (m := 4) p
  obtain short|⟨D,K,g,w⟩ := dichotomy pre
  · exact rejectShort a b m i j l tail read short
  have no : ¬ Computes true (pair f h) (4+s) := by
    intro u
    have := perimeter a b u
    omega
  have low : ∀ q, Quad (pair f h q) := by rintro (_|_) <;> assumption
  obtain ⟨Z,large,common⟩ := tail.obstruction w low read no
  obtain ⟨u,d,_,ind,levels⟩ := g.presentThree
  have joint (z) (hz : z ∈ Z) (y) (e : ∀ v ∈ u, wedge v.1 v.2 z y = 0) :
      pol f z y = 0 ∧ pol h z y = 0 := by
    choose! r hr using fun v hv => line v (e v hv)
    obtain ⟨x,hx⟩ := levels r fun v hv => (hr v hv).1
    let W := (rows r u).dualCoannihilator
    have inW (b) (hb : ∀ v ∈ u, r v b = 0) : b ∈ W :=
      (mem_dualCoannihilator _).mpr fun _ q =>
        (row_le.mpr (show ∀ v ∈ u, r v ∈ (LinearMap.applyₗ b : Dual F V →ₗ[F] F).ker
          from hb)) q
    have k := (common W x (fun y hy => hx y fun v hv =>
      (mem_dualCoannihilator _).mp hy _ (row_le.mp (le_refl (rows r u)) v hv))).2
      z hz (inW z fun v hv => (hr v hv).2.1)
    have h' := inW y fun v hv => (hr v hv).2.2
    exact ⟨k false y h',k true y h'⟩
  have reg : Regular u Z f h := by
    intro c
    fin_cases c
    · exact ⟨a,faithfulCost a n i,fun z hz y e => (joint z hz y e).1⟩
    · exact ⟨b,faithfulCost b n j,fun z hz y e => (joint z hz y e).2⟩
    refine ⟨a.add b,faithfulCost (a.add b) n l,fun z hz y e => ?_⟩
    change pol (f+h) z y = 0
    rw [map_add,Pi.add_apply,Pi.add_apply,(joint z hz y e).1,(joint z hz y e).2,zero_add]
  have patch (r : RowPair V → Dual F V) (hr : ∀ v ∈ u, r v = v.1 ∨ r v = v.2) :
      ∃ x, let W := (rows r u).dualCoannihilator
           2*s ≤ finrank F W ∧ ∀ y ∈ W, y+x ∈ D := by
    obtain ⟨x,hx⟩ := levels r fun v hv => (hr v hv).imp_right Or.inl
    have := rowBound r u
    have := Subspace.finrank_add_finrank_dualCoannihilator_eq (rows r u)
    refine ⟨x,by omega,fun y hy => hx y fun v hv => ?_⟩
    exact (mem_dualCoannihilator _).mp hy _ (row_le.mp (le_refl (rows r u)) v hv)
  obtain ⟨r,hr,strict⟩ := strictTests (ind u le_rfl) reg d (by omega) (by
    intro r hr
    obtain ⟨x,v,e⟩ := patch r hr
    exact (common _ x e).1 v)
  obtain ⟨x,sz,ok⟩ := patch r hr
  let W := (rows r u).dualCoannihilator
  obtain ⟨A,t',z⟩ := tail.clear (w.clear ok)
  obtain ⟨p,q⟩ := reads.mp read
  have run : Computes false (pair (f ∘ slice W x) (h ∘ slice W x)) s :=
    ⟨A,t',reads.mpr ⟨z _ p,z _ q⟩⟩
  have v : cost f + finrank F W < cost (f ∘ slice W x) + finrank F V := strict x 0
  have y : cost h + finrank F W < cost (h ∘ slice W x) + finrank F V := strict x 1
  have u : cost (f+h) + finrank F W < cost (f ∘ slice W x + h ∘ slice W x) +
      finrank F V := strict x 2
  change 2*s ≤ finrank F W at sz
  have a' := sliceQuad a W x
  have b' := sliceQuad b W x
  have := perimeter a' b' (last_gate a' b' (by omega) (by omega) (by omega) run)
  omega

end Incidence.BooleanQuadratic.Pairs
