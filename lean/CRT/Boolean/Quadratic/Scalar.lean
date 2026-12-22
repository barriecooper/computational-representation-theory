module

public import CRT.Boolean.Quadratic.Wedges

/-! # Scalar multiplicative complexity by isotropic restriction and symplectic splitting -/

@[expose] public section

namespace Incidence.BooleanQuadratic

open Module Submodule
variable {V : Type} [AddCommGroup V] [Module F V] {q : V → F}

/-- The alternating map of a quadratic truth table. -/
def form (h : Quad q) : V →ₗ[F] Dual F V :=
  LinearMap.mk₂ F (pol q)
    (fun x y a => (quad_iff _).mp h a x y)
    (by
      intro c x y
      rcases (show ∀ u : F, u = 0 ∨ u = 1 by decide) c with rfl | rfl
      · simp [pol]
        rw [add_assoc _ (q y), twice]
      · simp)
    (by
      intro a x y
      rw [symm_pol q a, (quad_iff _).mp h, symm_pol q a x, symm_pol q a y])
    (by
      intro c x y
      rcases (show ∀ u : F, u = 0 ∨ u = 1 by decide) c with rfl | rfl
      · simp [pol, CharTwo.add_self_eq_zero]
      · simp)

variable [FiniteDimensional F V]

/-- Rank of the polar map, with its radical retained. -/
noncomputable def polarRank (h : Quad q) := finrank F (form h).range

/-- An isotropic subspace has codimension at least half the rank. -/
theorem isotropic_rank (h : Quad q) (U : Submodule F V)
    (hu : ∀ x ∈ U, ∀ y ∈ U, pol q x y = 0) :
    polarRank h + 2 * finrank F U ≤ 2 * finrank F V := by
  let t := (form h).comp U.subtype
  have r : t.range ≤ U.dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    exact (mem_dualAnnihilator _).mpr (hu x x.property)
  have k : t.ker.map U.subtype ≤ (form h).ker := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact hy
  have e := (equivMapOfInjective U.subtype U.subtype_injective t.ker).finrank_eq
  have a := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have b := finrank_mono r
  have c := finrank_mono k
  have d := t.finrank_range_add_finrank_ker
  have f := (form h).finrank_range_add_finrank_ker
  unfold polarRank
  omega

/-- Lower bound applies to each class in the required space, even a
linear combination of outputs of an unrestricted sequential trace. -/
theorem rank_bound {ι : Type} {p : ι → V → F} {s b} (t : Computes b p s)
    (h : Quad q) (hq : pol q ∈ required p) : polarRank h ≤ 2*s := by
  obtain ⟨S,tr,e⟩ := t
  obtain ⟨U,d,k⟩ := tr.restrict
  have r := isotropic_rank h U (k _ (e hq))
  omega

end Incidence.BooleanQuadratic
namespace Incidence.BooleanQuadratic

open Module Submodule
variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {q : V → F}

/-- Split off a hyperbolic pair. The residual radical contains the old
radical and both pivots, which are independent modulo it. -/
theorem split_pair (h : Quad q) (a b : V) (hab : pol q a b = 1) :
    ∃ (l r : Dual F V) (k : Quad (q + ⇑l * ⇑r)), polarRank k + 2 ≤ polarRank h := by
  let l := form h a
  let r := form h b
  let k := h.add (quad_mul l r)
  refine ⟨l,r,k,?_⟩
  let K := (form h).ker
  let L := (form k).ker
  have la : l a = 0 := diag_pol q a
  have rb : r b = 0 := diag_pol q b
  have lb : l b = 1 := hab
  have ra : r a = 1 := (symm_pol q b a).trans hab
  have z (x : V) (hx : x ∈ K) (y : V) : pol q x y = 0 :=
    DFunLike.congr_fun (LinearMap.mem_ker.mp hx) y
  have vanish (x : V) (hx : x ∈ K) : l x = 0 ∧ r x = 0 :=
    ⟨(symm_pol q a x).trans (z x hx a), (symm_pol q b x).trans (z x hx b)⟩
  have e (x y : V) : form k x y = pol q x y + (l x * r y + l y * r x) := by
    change pol (q + ⇑l * ⇑r) x y = _
    rw [map_add, pol_mul]
    rfl
  have sub : K ≤ L := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    ext y
    rw [e, z x hx, (vanish x hx).1, (vanish x hx).2]
    simp
  have ha : a ∈ L := by
    apply LinearMap.mem_ker.mpr
    ext y
    rw [e, la, ra, zero_mul, zero_add, mul_one]
    exact twice (l y)
  have hb : b ∈ L := by
    apply LinearMap.mem_ker.mpr
    ext y
    rw [e, lb, rb, mul_zero, add_zero, one_mul]
    exact twice (r y)
  have na : a ∉ K := fun hx => one_ne_zero (ra.symm.trans (vanish a hx).2)
  have nb : b ∉ K ⊔ span F {a} := by
    intro hx
    obtain ⟨x,hx,y,hy,eq⟩ := mem_sup.mp hx
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
    have t := congrArg l eq
    rw [map_add, map_smul, la, (vanish x hx).1, lb, smul_zero, add_zero] at t
    exact zero_ne_one t
  have d : (K ⊔ span F {a}) ⊔ span F {b} ≤ L :=
    sup_le (sup_le sub ((span_singleton_le_iff_mem _ _).mpr ha))
      ((span_singleton_le_iff_mem _ _).mpr hb)
  have m := finrank_mono d
  rw [finrank_sup_span_singleton nb, finrank_sup_span_singleton na] at m
  have x := (form h).finrank_range_add_finrank_ker
  have y := (form k).finrank_range_add_finrank_ker
  unfold polarRank
  unfold K L at m
  omega

/-- Construct a parallel cover by repeated binary symplectic splitting.
This is an existence proof, with no pivot-search cost charged. -/
theorem scalar_cover {q : V → F} (h : Quad q) :
    ∃ s S, Wedges s S ∧ pol q ∈ S ∧ 2*s ≤ polarRank h := by
  by_cases hz : pol q = 0
  · exact ⟨0,⊥,.nil,by simp [hz],by simp⟩
  obtain ⟨a,b,hab⟩ : ∃ a b, pol q a b = 1 := by
    by_contra! he
    apply hz
    funext a b
    exact (show ∀ x : F, x ≠ 1 → x = 0 by decide) _ (he a b)
  obtain ⟨l,r,k,d⟩ := split_pair h a b hab
  obtain ⟨s,S,t,m,c⟩ := scalar_cover k
  refine ⟨s+1,_,.cons t l r,?_,by omega⟩
  rw [map_add, pol_mul] at m
  exact mem_sup.mpr ⟨_,m,_,subset_span (Set.mem_singleton _),by rw [add_assoc, twice, add_zero]⟩
termination_by polarRank h
decreasing_by omega

omit [Module F V] [FiniteDimensional F V] in
/-- Every parallel trace is licensed chronologically at the same gate count. -/
theorem forget_parallel {n : ℕ} {S : Space V} (t : Trace true n S) : Trace false n S := by
  induction t with
  | nil => exact .nil
  | gate _ f g ha hb _ ih => exact .gate ih f g ha hb (by simp)

/-- Mirwald–Schnorr scalar formula. A parallel witness attains the lower
bound for all chronological traces, including rank zero. -/
theorem scalar_exact (h : Quad q) :
    ∃ s, polarRank h = 2*s ∧ Computes true (fun _ : Unit => q) s ∧
      Computes false (fun _ : Unit => q) s ∧
      ∀ n, Computes false (fun _ : Unit => q) n → s ≤ n := by
  obtain ⟨s,S,w,m,c⟩ := scalar_cover h
  have e : required (fun _ : Unit => q) ≤ S := by
    apply span_le.mpr
    rintro _ ⟨_,rfl⟩
    exact m
  have t := parallel_iff.mpr w
  have u : Computes false (fun _ : Unit => q) s := ⟨S,forget_parallel t,e⟩
  have a : pol q ∈ required (fun _ : Unit => q) := subset_span ⟨(),rfl⟩
  refine ⟨s,le_antisymm (rank_bound u h a) c,⟨S,t,e⟩,u,?_⟩
  intro n hn
  have d := rank_bound hn h a
  omega

end Incidence.BooleanQuadratic
