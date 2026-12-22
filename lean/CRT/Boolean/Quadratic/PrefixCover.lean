module

public import CRT.Boolean.Quadratic.Anchor

/-!
# Simultaneous recovery over a realised prefix

A quotient cover pays once for each parallel register shared by the entire
suffix. The high representative in the simulation is purely formal.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic

open Module Submodule
variable {V : Type} [AddCommGroup V] [Module F V]
variable {U W D S : Space V} {m n r : ℕ} {h : V → F}

/-- One list of projected wedges must cover the whole demand space. -/
def PrefixCover (U D : Space V) (m : ℕ) :=
  ∃ W, Wedges m W ∧ D.map U.mkQ ≤ W.map U.mkQ

/-- A simultaneous prefix cover is equivalent to recovering all demands
by one parallel bank of m new gates with free access to U. -/
theorem prefixCover_iff : PrefixCover U D m ↔
    ∃ W, Trace true m W ∧ D ≤ U ⊔ W := by
  simp only [PrefixCover, parallel_iff, map_le_iff_le_comap, comap_map_eq, ker_mkQ,
    sup_comm U]

omit [Module F V] in
/-- Recovering offsets from one representative recovers every pair. -/
theorem pair_recovery {f g : V → F} (a : pol (f+h) ∈ S) (b : pol (g+h) ∈ S) :
    pol (f+g) ∈ S := by
  have c := S.add_mem a b
  rwa [← map_add, add_add_add_comm, twice, add_zero] at c

/-- Append the bank to the actual prefix, retaining its full cost. -/
theorem Wedges.append_bank (w : Wedges m W) (t : Trace true n U) :
    Trace true (n+m) (U ⊔ W) := by
  exact parallel_iff.mpr ((parallel_iff.mp t).join w)

/-- All polar tables in a parallel bank are additive in each argument. -/
theorem bank_low (w : Wedges m W) : W ≤ additive V := by
  induction w with
  | nil => exact bot_le
  | cons _ l k ih =>
    rw [← pol_mul]
    exact sup_le ih ((span_singleton_le_iff_mem _ _).mpr ((mem_additive _).mpr (quad_mul l k)))

/-- Licensed suffix over U with m high gates and r low gates. S records
all actual registers and D records only the differences from h. -/
inductive Block (U : Space V) (h : V → F) : ℕ → ℕ → Space V → Space V → Prop
  | start : Block U h 0 0 ⊥ U
  | high {m r : ℕ} {D S : Space V} (prev : Block U h m r D S) (f g : V → F)
      (a : pol f ∈ S) (b : pol g ∈ S) (x : Quad f) (y : Quad g)
      (e : residue (f*g) = residue h) :
      Block U h (m+1) r (push D (f*g+h)) (push S (f*g))
  | low {m r : ℕ} {D S : Space V} (prev : Block U h m r D S) (f g : V → F)
      (a : pol f ∈ S) (b : pol g ∈ S) (x : Quad f) (y : Quad g)
      (q : Quad (f*g)) : Block U h m (r+1) D (push S (f*g))

omit [Module F V] in
/-- The two counters charge exactly the chronological continuation. -/
theorem Block.trace (p : Block U h m r D S) (t : QuadraticInputs n U) :
    QuadraticInputs (n+m+r) S := by
  induction p with
  | start => exact t
  | @high m r D S _ f g a b x y _ ih =>
    rw [show n+(m+1)+r = n+m+r+1 by omega]
    exact .gate ih f g a b x y
  | low _ f g a b x y _ ih => exact .gate ih f g a b x y

variable [Fintype V]

private theorem replay (p : Block U h m r D S) (bad : ¬ Quad h)
    (t : Trace true n W) (u : U ≤ W) (d : D ≤ W) :
    ∃ T, Trace true (n+r) T ∧ W ≤ T ∧ S ≤ push T h := by
  induction p with
  | start => exact ⟨W,t,le_rfl,u.trans le_sup_left⟩
  | @high m r D S _ f g _ _ _ _ _ ih =>
    obtain ⟨T,b,i,c⟩ := ih (le_sup_left.trans d)
    refine ⟨T,b,i,sup_le c ?_⟩
    rw [span_singleton_le_iff_mem]
    have a : pol (f*g+h) ∈ T := i (d (mem_sup_right (subset_span (Set.mem_singleton _))))
    have z : pol h ∈ push T h := mem_sup_right (subset_span (Set.mem_singleton _))
    have e := (push T h).add_mem (mem_sup_left a) z
    rwa [← map_add, add_assoc, twice, add_zero] at e
  | low _ f g a b x y q ih =>
    obtain ⟨T,j,i,c⟩ := ih d
    have l := bank_low (parallel_iff.mp j)
    have z := Trace.gate (forget_parallel j) f g (drop_anchor bad l f (c a) x)
      (drop_anchor bad l g (c b) y) (by simp)
    have low : push T (f*g) ≤ additive V :=
      sup_le l ((span_singleton_le_iff_mem _ _).mpr ((mem_additive _).mpr q))
    refine ⟨_,z.flatten (fun v e => (mem_additive v).mp (low e)),i.trans le_sup_left,?_⟩
    exact sup_le (c.trans (sup_le_sup_right le_sup_left _)) (le_sup_right.trans le_sup_left)

/-- Place the common bank before all uses. Every quadratic readout of
the licensed suffix survives at the total budget, including interleaved
low products whose operands depend on earlier cancellations. -/
theorem Block.parallel (p : Block U h m r D S) (bad : ¬ Quad h)
    (t : Trace true n U) (cover : PrefixCover U D m) :
    ∃ T, Trace true (n+m+r) T ∧ ∀ f, pol f ∈ core S → pol f ∈ T := by
  obtain ⟨W,w,d⟩ := prefixCover_iff.mp cover
  obtain ⟨T,j,_,c⟩ := replay p bad ((parallel_iff.mp w).append_bank t) le_sup_left d
  exact ⟨T,j,fun f a => drop_anchor bad (bank_low (parallel_iff.mp j)) f (c a.1)
    ((mem_additive _).mp a.2)⟩

/-- A complete obstruction test for one spare parallel gate. If internal
wedges fail, it suffices to reject each single outside wedge extension,
even when the replacement may discard the entire original prefix. -/
theorem no_parallel_extension {ι : Type} {q : ι → V → F}
    (inside : ¬ Generated (required q))
    (outside : ∀ l r : Dual F V, wedge l r ∉ required q →
      ¬ Generated (required q ⊔ span F {wedge l r}))
    (budget : n ≤ finrank F (required q) + 1) : ¬ Computes true q n := by
  rintro ⟨T,t,e⟩
  have gen := (parallel_iff.mp t).generated
  obtain ⟨l,r,m,out⟩ : ∃ l r : Dual F V, wedge l r ∈ T ∧ wedge l r ∉ required q := by
    by_contra! h
    exact inside ((le_antisymm (gen _ h) e) ▸ gen)
  have sub : required q ⊔ span F {wedge l r} ≤ T :=
    sup_le e ((span_singleton_le_iff_mem _ _).mpr m)
  have eq := Submodule.eq_of_le_of_finrank_le sub (by
    rw [finrank_sup_span_singleton (K := F) (V := V → V → F)
      (p := required q) (v := wedge l r) out]
    exact t.bound.trans budget)
  exact outside l r out (eq.symm ▸ gen)

end Incidence.BooleanQuadratic
