module

public import CRT.Boolean.Quadratic.CoverBound
public import CRT.Boolean.Quadratic.XAG

/-! # Three scalar prices for a pair of binary quadratic outputs

Start with `budget`. Each useful product contributes to the first output,
the second or both. The minimum can therefore be taken over a single
quadratic common part. Affine tails and unused products are free to change.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic.Pairs

open Module Submodule
variable {V : Type} [AddCommGroup V]

/-- Two simultaneous outputs, indexed by false and true respectively. -/
def pair (f h : V → F) (i : Bool) := if i then h else f

/-- Both readouts must be available from the same store. -/
theorem reads {f h : V → F} {S : Space V} :
    required (pair f h) ≤ S ↔ pol f ∈ S ∧ pol h ∈ S := by
  rw [required,span_le]
  constructor
  · exact fun e => ⟨e ⟨false,rfl⟩,e ⟨true,rfl⟩⟩
  rintro ⟨a,b⟩ _ ⟨i,rfl⟩
  cases i
  · exact a
  · exact b

/-- Include idle slots when comparing to an exact count. -/
theorem pad {ι : Type} {q : ι → V → F} {t : Bool} {n s : ℕ}
    (h : Computes t q n) (le : n ≤ s) : Computes t q s := by
  obtain ⟨S,p,m⟩ := h
  refine ⟨S,?_,m⟩
  induction le with
  | refl => exact p
  | step _ ih => simpa [push] using ih.gate 0 0 (by simp) (by simp) (by simp)

variable [Module F V] [FiniteDimensional F V] {f h g : V → F}

open Classical in
/-- Half polar rank. Only the quadratic branch is used in price statements. -/
noncomputable def cost (f : V → F) := if a : Quad f then polarRank a / 2 else 0

/-- Symplectic splitting attains the exact scalar price. -/
theorem scalar (a : Quad f) :
    polarRank a = 2 * cost f ∧ ∃ S, Wedges (cost f) S ∧ pol f ∈ S := by
  obtain ⟨n,r,⟨S,t,m⟩,_⟩ := scalar_exact a
  have e : cost f = n := by rw [cost,dite_eq_left a,r]; omega
  rw [e]
  exact ⟨r,S,parallel_iff.mp t,m (subset_span ⟨(),rfl⟩)⟩

/-- Any single covered class costs at most the presentation length. -/
theorem covered {S : Space V} {n : ℕ} (a : Quad f) (w : Wedges n S) (m : pol f ∈ S) :
    cost f ≤ n := by
  have p : Computes true (fun _ : Unit => f) n := by
    refine ⟨S,parallel_iff.mpr w,span_le.mpr ?_⟩
    rintro _ ⟨_,rfl⟩
    exact m
  have e := rank_bound p a (subset_span ⟨(),rfl⟩)
  rw [(scalar a).1] at e
  omega

/-- Subadditivity, also allowing affine corrections to the sum. -/
theorem triangle (a : Quad f) (b : Quad h) (c : Quad g) (e : pol g = pol f + pol h) :
    cost g ≤ cost f + cost h := by
  obtain ⟨S,w,m⟩ := (scalar a).2
  obtain ⟨T,v,k⟩ := (scalar b).2
  exact covered c (w.join v) (e.symm ▸ mem_sup.mpr ⟨_,m,_,k,rfl⟩)

omit [Module F V] [FiniteDimensional F V] in
private theorem peel {S : Space V} {p : V → F} (m : pol f ∈ push S p) :
    pol f ∈ S ∨ pol (f+p) ∈ S := by
  obtain ⟨u,k,c,rfl⟩ := (readout _ _ _).mp m
  rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) c with rfl|rfl
  · left; simpa using k
  right
  rwa [one_smul,add_assoc,twice,add_zero]

private theorem group {S : Space V} {s : ℕ} (w : Wedges s S) (a : Quad f) (b : Quad h)
    (m : pol f ∈ S) (k : pol h ∈ S) :
    ∃ g, Quad g ∧ cost g + cost (f+g) + cost (h+g) ≤ s := by
  induction w generalizing f h with
  | nil =>
    have z : Quad (0 : V → F) := by rw [quad_iff]; simp
    exact ⟨0,z,by rw [add_zero,add_zero]; have := covered a .nil m; have := covered b .nil k
                  have := covered z .nil (by simp); omega⟩
  | @cons n S _ l r ih =>
    let p := ⇑l * ⇑r
    have q : Quad p := quad_mul l r
    have one : cost p ≤ 1 := by
      apply covered q (Wedges.cons .nil l r)
      rw [show pol p = _ from pol_mul l r]
      exact mem_sup_right (mem_span_singleton_self _)
    rw [← pol_mul] at m k
    rcases peel (p := p) m with mf|mf <;> rcases peel (p := p) k with mh|mh
    · obtain ⟨g,c,e⟩ := ih a b mf mh
      exact ⟨g,c,by omega⟩
    · obtain ⟨g,c,e⟩ := ih a (b.add q) mf mh
      have u := triangle ((b.add q).add c) q (b.add c)
        (by rw [← map_add,add_right_comm (h+p),add_assoc h,twice,add_zero])
      exact ⟨g,c,by omega⟩
    · obtain ⟨g,c,e⟩ := ih (a.add q) b mf mh
      have u := triangle ((a.add q).add c) q (a.add c)
        (by rw [← map_add,add_right_comm (f+p),add_assoc f,twice,add_zero])
      exact ⟨g,c,by omega⟩
    · obtain ⟨g,c,e⟩ := ih (a.add q) (b.add q) mf mh
      have u := triangle c q (c.add q) (map_add _ _ _)
      refine ⟨g+p,c.add q,?_⟩
      rw [add_comm g p] at u
      rw [add_comm g p,← add_assoc,← add_assoc h]
      omega

/-- Exact feasibility by the three scalar groups. Repetition and zero groups
are permitted. Any alternating common table has a representative by `realize`. -/
theorem budget (a : Quad f) (b : Quad h) (s : ℕ) :
    Computes true (pair f h) s ↔ ∃ g, Quad g ∧ cost g + cost (f+g) + cost (h+g) ≤ s := by
  constructor
  · rintro ⟨S,t,m⟩
    exact group (parallel_iff.mp t) a b (reads.mp m).1 (reads.mp m).2
  rintro ⟨g,c,e⟩
  obtain ⟨G,w,m⟩ := (scalar c).2
  obtain ⟨A,v,i⟩ := (scalar (a.add c)).2
  obtain ⟨B,u,j⟩ := (scalar (b.add c)).2
  apply pad _ e
  refine ⟨_,parallel_iff.mpr ((w.join v).join u),reads.mpr ⟨?_,?_⟩⟩
  · exact mem_sup_left (mem_sup.mpr ⟨_,m,_,i,by rw [map_add,add_comm,add_assoc,twice,add_zero]⟩)
  · exact mem_sup.mpr ⟨_,mem_sup_left m,_,j,by rw [map_add,add_comm,add_assoc,twice,add_zero]⟩

/-- Each useful coefficient pattern contributes to two of the three sums. -/
theorem perimeter (a : Quad f) (b : Quad h) {s : ℕ} (t : Computes true (pair f h) s) :
    cost f + cost h + cost (f+h) ≤ 2*s := by
  obtain ⟨g,c,e⟩ := (budget a b s).mp t
  have i := triangle (a.add c) c a (by rw [← map_add,add_assoc,twice,add_zero])
  have j := triangle (b.add c) c b (by rw [← map_add,add_assoc,twice,add_zero])
  have k := triangle (a.add c) (b.add c) (a.add b)
    (by rw [← map_add,add_add_add_comm f g h g,twice,add_zero])
  omega

end Incidence.BooleanQuadratic.Pairs
