module

public import CRT.Boolean.Quadratic.PrefixCover
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Linear obstructions from binary quadratic equations

Start with `delta` on a proposed span. For an extension compare `shift`
with `delta` on the original target using `rows`. The two tests may
use different linear combinations of the same necessary equations.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic.QuadraticTests

open Module Submodule
variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
variable (Q : QuadraticMap F V W) (T : Submodule F V)

/-- The polar values that must disappear for additivity on the candidate. -/
def cross : Submodule F W :=
  span F {w | ∃ x ∈ T, ∃ y ∈ T, Q.polarBilin x y = w}

/-- Every individual polar value is discarded. -/
theorem cross_mem {x y : V} (hx : x ∈ T) (hy : y ∈ T) :
    Q.polarBilin x y ∈ cross Q T := subset_span ⟨x,hx,y,hy,rfl⟩

private theorem expand (x y : V) : Q (x+y) = Q x + Q y + Q.polarBilin x y := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  abel

/-- Universal linear test on the candidate. Homogeneity becomes linear
because every scalar of the binary field squares to itself. -/
def delta : T →ₗ[F] W ⧸ cross Q T where
  toFun t := (cross Q T).mkQ (Q t)
  map_add' x y := by
    have h : (cross Q T).mkQ (Q.polarBilin x y) = 0 :=
      (Quotient.mk_eq_zero _).mpr (cross_mem Q T x.property y.property)
    rw [Submodule.coe_add, expand, map_add, h, add_zero, map_add]
  map_smul' k t := by
    have e : k*k = k := by decide +revert
    rw [Submodule.coe_smul_of_tower, QuadraticMap.map_smul, e, map_smul]
    rfl

/-- Precisely the combinations killing the cross terms restrict linearly.
The quotient lift is uniquely determined on every residue class. -/
theorem universal (f : Dual F W) :
    (∃ d : Dual F T, ∀ t : T, d t = f (Q t)) ↔ cross Q T ≤ LinearMap.ker f := by
  constructor
  · rintro ⟨d,h⟩
    apply span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    have e := map_add d (⟨x,hx⟩ : T) ⟨y,hy⟩
    rw [h,h,h,Submodule.coe_add] at e
    change f (Q.polarBilin x y) = 0
    change f (Q (x+y)) = f (Q x) + f (Q y) at e
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
      map_sub, map_sub, e, add_sub_cancel_left, sub_self]
  · exact fun h => ⟨((cross Q T).liftQ f h).comp (delta Q T),fun _ => rfl⟩

/-- Any generating set of zeros forces the whole obstruction to vanish.
The set may be empty, in which case its span is zero. -/
theorem generated (G : Set V) (zeros : ∀ g ∈ G, Q g = 0)
    (gen : T ≤ span F (G ∩ (T : Set V))) : delta Q T = 0 := by
  ext t
  have h : T ≤ (LinearMap.ker (delta Q T)).map T.subtype := by
    apply gen.trans
    apply span_le.mpr
    rintro g ⟨hg,ht⟩
    refine ⟨⟨g,ht⟩,?_,rfl⟩
    change (cross Q T).mkQ (Q g) = 0
    rw [zeros g hg,map_zero]
  obtain ⟨j,hj,e⟩ := h t.property
  exact (Subtype.ext e : j = t) ▸ (LinearMap.mem_ker.mp hj)

/-- Translated test on the same domain and with the same quotient as delta. -/
def shift (s : V) : T →ₗ[F] W ⧸ cross Q T :=
  delta Q T + (cross Q T).mkQ.comp ((Q.polarBilin s).domRestrict T)

/-- When the anchor solves the equations, shifting simply evaluates in its coset. -/
theorem shift_apply {s : V} (hs : Q s = 0) (t : T) :
    shift Q T s t = (cross Q T).mkQ (Q (t+s)) := by
  rw [add_comm (t : V), expand, hs, zero_add, map_add]
  rfl

/-- The row intersection detects exactly when the sum of the two kernels
is proper. Algebraic duals suffice even without finite dimensionality. -/
theorem rows (s : V) :
    ((delta Q T).ker ⊔ (shift Q T s).ker).dualAnnihilator =
      (delta Q T).dualMap.range ⊓ (shift Q T s).dualMap.range := by
  rw [dualAnnihilator_sup_eq, LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker]

/-- One new direction adds exactly the mixed polar values. -/
theorem extension_cross (s : V) :
    cross Q (T ⊔ span F {s}) = cross Q T ⊔ T.map (Q.polarBilin s) := by
  have hs : s ∈ T ⊔ span F {s} := mem_sup_right (subset_span (Set.mem_singleton _))
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_sup.mp hx
    obtain ⟨m,hm,n,hn,rfl⟩ := mem_sup.mp hy
    obtain ⟨k,rfl⟩ := mem_span_singleton.mp hj
    obtain ⟨l,rfl⟩ := mem_span_singleton.mp hn
    have sym : Q.polarBilin i s = Q.polarBilin s i := QuadraticMap.polar_comm _ _ _
    have diag : Q.polarBilin s s = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, twice, map_zero,
        sub_sub, twice, sub_zero]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      sym, diag, smul_zero, add_zero]
    exact add_mem (add_mem (mem_sup_left (cross_mem Q T hi hm))
      (smul_mem _ _ (mem_sup_right ⟨m,hm,rfl⟩))) (smul_mem _ _ (mem_sup_right ⟨i,hi,rfl⟩))
  · refine sup_le (span_le.mpr ?_) ?_
    · rintro _ ⟨i,hi,j,hj,rfl⟩
      exact cross_mem _ _ (mem_sup_left hi) (mem_sup_left hj)
    · rintro _ ⟨i,hi,rfl⟩
      exact cross_mem _ _ hs (mem_sup_left hi)

/-- Compatibility of the equations transports the discarded space.
Apply also to inverse coordinate changes to obtain invariance. -/
theorem transport {V' W' : Type} [AddCommGroup V'] [Module F V']
    [AddCommGroup W'] [Module F W'] (P : QuadraticMap F V' W')
    (u : V →ₗ[F] V') (v : W →ₗ[F] W') (h : ∀ x, P (u x) = v (Q x)) :
    cross P (T.map u) = (cross Q T).map v := by
  unfold cross
  rw [Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    refine ⟨_,⟨x,hx,y,hy,rfl⟩,?_⟩
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, h, map_sub]
  · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
    refine ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,?_⟩
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, h, map_sub]

/-- A single coefficient vector works on the extension exactly when it
kills the old cross terms and gives identical rows at both origins. -/
theorem same (s : V) (f : Dual F W) :
    cross Q (T ⊔ span F {s}) ≤ f.ker ↔
    cross Q T ≤ f.ker ∧ ∀ t ∈ T, f (Q (s+t) - Q s) = f (Q t) := by
  rw [extension_cross, sup_le_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h t ht
    have e := LinearMap.mem_ker.mp (h (show Q.polarBilin s t ∈ T.map (Q.polarBilin s)
      from ⟨t,ht,rfl⟩))
    rw [expand, map_sub, map_add, e, add_zero, map_add, add_sub_cancel_left]
  · rintro h _ ⟨t,ht,rfl⟩
    rw [LinearMap.mem_ker, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
      map_sub, h t ht, sub_self]

/-- The two kernels together contain the target parts of all solutions.
A proper sum therefore provides a nonzero common annihilator. -/
theorem parts {s : V} (hs : Q s = 0) (t : T)
    (h : Q t = 0 ∨ Q (t+s) = 0) :
    t ∈ (delta Q T).ker ⊔ (shift Q T s).ker := by
  rcases h with h | h
  · apply mem_sup_left
    change (cross Q T).mkQ (Q t) = 0
    rw [h,map_zero]
  · apply mem_sup_right
    rw [LinearMap.mem_ker, shift_apply Q T hs, h, map_zero]

/-- Exhibit a common row by evaluating two possibly different scalar
combinations on the two cosets. Only internal polar values must vanish. -/
theorem common (s : V) (hs : Q s = 0) (f g : Dual F W)
    (hf : cross Q T ≤ f.ker) (hg : cross Q T ≤ g.ker)
    (φ : Dual F T) (i : ∀ t : T, f (Q t) = φ t)
    (j : ∀ t : T, g (Q (t+s)) = φ t) :
    (delta Q T).ker ⊔ (shift Q T s).ker ≤ φ.ker := by
  apply sup_le
  · intro t h
    have e := congrArg ((cross Q T).liftQ f hf) (LinearMap.mem_ker.mp h)
    rw [map_zero] at e
    rw [LinearMap.mem_ker, ← i]
    exact e
  · intro t h
    rw [LinearMap.mem_ker, shift_apply Q T hs] at h
    have e := congrArg ((cross Q T).liftQ g hg) h
    rw [map_zero] at e
    rw [LinearMap.mem_ker, ← j]
    exact e

end Incidence.BooleanQuadratic.QuadraticTests
