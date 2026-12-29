module

public import CRT.Boolean.Quadratic.ShortPrice

/-! # One tail tested on many slices

Fix the linear increments before choosing a slice. If any slice spends
the full two dimensions per gate, the same substitution proof lifts
its quadratic readouts. All other slices still constrain those increments.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs
open Module Submodule
variable {V : Type} [AddCommGroup V] [Module F V] {D : Set V}
  {S T B : Space V} {m s : ℕ} {Z W : Submodule F V} {x : V}

/-- On pairs of points of the region separated by Z, each wire has a
single linear increment. No translation invariance of D is assumed. -/
def Slopes (D : Set V) (Z : Submodule F V) (S : Space V) :=
  ∀ f, pol f ∈ S → ∃ l : Dual F V, ∀ y ∈ D, ∀ z ∈ D, y+z ∈ Z → f y + f z = l (y+z)

private theorem quietOn (h : Slopes D Z S) (d : ∀ y ∈ W, y+x ∈ D) :
    Quiet (slice W x) S (Z.comap W.subtype) := by
  intro f hf u hu v
  obtain ⟨l,k⟩ := h f hf
  have e (w : W) : f (slice W x (u+w)) + f (slice W x w) = l u := by
    have r : slice W x (u+w) + slice W x w = u := by
      simp only [slice,Submodule.coe_add,add_add_add_comm _ x _ x,twice,add_zero,add_assoc]
    exact (k _ (d _ (u+w).property) _ (d _ w.property) (r.symm ▸
      (show (u : V) ∈ Z from hu))).trans (congrArg l r)
  have j := e 0
  rw [add_zero] at j
  change f (slice W x (u+v)) + f (slice W x u) + f (slice W x v) + f (slice W x 0) = 0
  rw [add_right_comm _ (f (slice W x u)) (f (slice W x v)), e,add_assoc,j,twice]

variable [FiniteDimensional F V]

private theorem simultaneous (p : Tail S s T) (free : ∀ f, pol f ∈ S → MatchOn D ⊥ f)
    (w : Wedges m B) :
    ∃ Z : Submodule F V, Slopes D Z T ∧ finrank F V ≤ finrank F Z + 2*s ∧
      ∀ (W : Submodule F V) (x : V), (∀ y ∈ W, y+x ∈ D) →
        finrank F W ≤ finrank F ↥(Z.comap W.subtype) + 2*s ∧
        (finrank F ↥(Z.comap W.subtype) + 2*s ≤ finrank F W →
          Substitutes (slice W x) D T B (m+s)) := by
  induction p with
  | nil =>
    refine ⟨⊤,?_,by simp,fun W x _ => ⟨by rw [Submodule.comap_top,finrank_top]; omega,fun _ =>
      ⟨fun f h _ => free f h,B,w,le_rfl,?_⟩⟩⟩
    · intro f hf
      obtain ⟨v,j,k⟩ := free f hf
      obtain ⟨l,e⟩ := affine_parts j
      exact ⟨l,fun y hy z hz _ => by rw [k hy,k hz,e,e z,add_add_add_comm,twice,add_zero,map_add]⟩
    intro f hf _
    obtain ⟨v,j,k⟩ := free f hf
    exact ⟨v,by rw [show pol v = 0 from j]; simp,k⟩
  | @gate n A _ f g a b ih =>
    obtain ⟨Z,h,j,t⟩ := ih
    obtain ⟨l,i⟩ := h f a
    obtain ⟨r,k⟩ := h g b
    let Y := Z ⊓ l.ker ⊓ r.ker
    refine ⟨Y,?_,by have := cutDim Z l; have := cutDim (Z ⊓ l.ker) r; unfold Y; omega,?_⟩
    · intro v hv
      obtain ⟨u,e,c,rfl⟩ := (readout _ _ _).mp hv
      obtain ⟨q,o⟩ := h u e
      refine ⟨q,fun y hy z hz m => ?_⟩
      have same : ∀ u v : F, u+v=0 → u=v := by decide
      have ef := same _ _ ((i y hy z hz m.1.1).trans (LinearMap.mem_ker.mp m.1.2))
      have eg := same _ _ ((k y hy z hz m.1.1).trans (LinearMap.mem_ker.mp m.2))
      simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,ef,eg,add_add_add_comm (u y),
        o y hy z hz m.1.1,twice,add_zero]
    intro W x d
    obtain ⟨e,u⟩ := t W x d
    let U := Z.comap W.subtype
    let L := (l.prod r).comp (W.subtype.comp U.subtype)
    have eq : L.ker.map U.subtype = Y.comap W.subtype := by
      ext z
      constructor
      · rintro ⟨v,hv,rfl⟩
        have q : (l v.val,r v.val) = ((0:F),(0:F)) := LinearMap.mem_ker.mp hv
        exact ⟨⟨v.property,(Prod.mk.inj q).1⟩,(Prod.mk.inj q).2⟩
      intro hz
      exact ⟨⟨z,hz.1.1⟩,LinearMap.mem_ker.mpr (Prod.ext (LinearMap.mem_ker.mp hz.1.2)
        (LinearMap.mem_ker.mp hz.2)),rfl⟩
    have j := (equivMapOfInjective U.subtype U.subtype_injective L.ker).finrank_eq
    rw [eq] at j
    have := L.finrank_range_add_finrank_ker
    have := L.range.finrank_le
    have two : finrank F (F × F) = 2 := by simp
    change finrank F W ≤ finrank F U + 2*n at e
    refine ⟨by omega,fun sz => advance a b (quietOn h d) ?_ (u (by change finrank F U + _ ≤ _; omega))⟩
    intro α β
    obtain ⟨v,hv⟩ := LinearMap.range_eq_top.mp
      (show L.range = ⊤ from eq_top_of_finrank_eq (by omega)) (α,β)
    have pair : (l v.val,r v.val) = (α,β) := hv
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    have m : slice W x v.val + slice W x 0 = v.val := by simp [slice,add_assoc,twice]
    have z : slice W x v.val + slice W x 0 ∈ Z := by rw [m]; exact v.property
    have q := quietOn h d
    refine ⟨v.val,v.property,?_,?_⟩
    · rw [q.shift a v.property,i (slice W x v.val) (d _ v.val.property) (slice W x 0) (d _ W.zero_mem) z,m]
    rw [q.shift b v.property,k (slice W x v.val) (d _ v.val.property) (slice W x 0) (d _ W.zero_mem) z,m]

/-- For any number of quadratic outputs, either lift or exhibit one space
whose nonzero intersections give common radicals on *every* large slice. -/
theorem Tail.obstruction {ι : Type} {q : ι → V → F} (p : Tail S s T)
    (win : Window S D m) (low : ∀ i, Quad (q i)) (read : required q ≤ T)
    (no : ¬ Computes true q (m+s)) :
    ∃ Z : Submodule F V, finrank F V ≤ finrank F Z + 2*s ∧
      ∀ (W : Submodule F V) (x : V), (∀ y ∈ W, y+x ∈ D) →
        (2*s ≤ finrank F W → ∃ z ∈ Z, z ∈ W ∧ z ≠ 0) ∧
        ∀ z ∈ Z, z ∈ W → ∀ i, ∀ y ∈ W, pol (q i) z y = 0 := by
  obtain ⟨B,w,cover⟩ := win.cover
  obtain ⟨Z,h,j,t⟩ := simultaneous p win.free w
  refine ⟨Z,j,fun W x d => ⟨?_,?_⟩⟩
  · intro sz
    by_contra! e
    have eq : Z.comap W.subtype = ⊥ :=
      eq_bot_iff.mpr fun z hz => Subtype.ext (e z hz z.property)
    obtain ⟨C,r,sub,sim⟩ := ((t W x d).2 (by rw [eq,finrank_bot,zero_add]; exact sz)).2
    apply no
    refine ⟨C,parallel_iff.mpr r,span_le.mpr ?_⟩
    rintro _ ⟨i,rfl⟩
    obtain ⟨v,g,k⟩ := sim _ (read (subset_span ⟨i,rfl⟩)) (sliceQuad (low i) W x)
    have a := sub (cover (q i+v) ((low i).add ((mem_additive _).mp (bank_low r g)))
      (fun y hy => by rw [Pi.add_apply,k hy,twice]))
    rw [map_add] at a
    change pol (q i) ∈ C
    simpa only [add_assoc,twice,add_zero] using C.add_mem a g
  intro z hz hw i y hy
  rw [← show pol (q i ∘ slice W x) ⟨z,hw⟩ ⟨y,hy⟩ = pol (q i) z y from
    pullback (low i) x W.subtype ⟨z,hw⟩ ⟨y,hy⟩]
  exact quietOn h d _ (read (subset_span ⟨i,rfl⟩)) _ hz _

end Incidence.BooleanQuadratic.Pairs
