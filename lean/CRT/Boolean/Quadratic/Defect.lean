module

public import CRT.Boolean.Quadratic.Frontier

/-!
# Chronological defect

Restrict the quotient by additive polar tables to each store. Its kernel
is the quadratic part. A gate adds either nothing, one kernel dimension,
or one quotient dimension. No truncation of a register is involved.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic

open Module Submodule
variable {V : Type} [AddCommGroup V]

/-- Additive in the first argument. On actual polar tables this is exactly
the degree-two test. No claim of alternation for arbitrary ambient tables. -/
def additive (V : Type) [AddCommGroup V] : Space V where
  carrier := {B | ∀ a x y, B (x+y) a = B x a + B y a}
  zero_mem' := by simp
  add_mem' := by
    intro B C h k a x y
    simp only [Pi.add_apply, h a x y, k a x y]
    abel
  smul_mem' := by
    intro c B h a x y
    simp only [Pi.smul_apply, h a x y, smul_add]

/-- On actual polar tables, additivity detects degree at most two. -/
theorem mem_additive (f : V → F) : pol f ∈ additive V ↔ Quad f := (quad_iff f).symm

def core (S : Space V) := S ⊓ additive V

/-- Image of the prefix under the quotient by quadratic classes. -/
def high (S : Space V) := S.map (additive V).mkQ

/-- The high part of a truth table modulo quadratic functions. -/
def residue (f : V → F) := (additive V).mkQ (pol f)

theorem residue_zero (f : V → F) : residue f = 0 ↔ Quad f :=
  (Submodule.Quotient.mk_eq_zero _).trans (mem_additive f)

/-- High parts agree precisely when XOR cancels to a quadratic wire. -/
theorem residue_eq (f g : V → F) : residue f = residue g ↔ Quad (f+g) := by
  rw [← residue_zero]
  simp only [residue, map_add]
  exact (show ∀ x y : (V → V → F) ⧸ additive V, x = y ↔ x+y = 0 from
    fun x y => ⟨fun e => e ▸ twice y, fun e => add_right_cancel (e.trans (twice y).symm)⟩)
    _ _

theorem high_push (S : Space V) (f : V → F) :
    high (push S f) = high S ⊔ span F {residue f} := by
  rw [high, push, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  rfl

/-- An old residue can be cancelled with an available wire in any actual store. -/
theorem Trace.represent {S : Space V} {s b} (t : Trace b s S) (B : V → V → F)
    (m : B ∈ S) : ∃ f, pol f = B := by
  induction t generalizing B with
  | nil => exact ⟨0, by rw [map_zero]; exact (show B = 0 from m).symm⟩
  | gate _ f g _ _ _ ih =>
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp m
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hz
    obtain ⟨u,rfl⟩ := ih y hy
    exact ⟨u + c • (f*g),by rw [map_add, map_smul]⟩

theorem Trace.cancel_iff {S : Space V} {s b} (t : Trace b s S) (p : V → F) :
    residue p ∈ high S ↔ ∃ u, pol u ∈ S ∧ Quad (p+u) := by
  constructor
  · intro m
    obtain ⟨B,h,e⟩ := mem_map.mp m
    obtain ⟨u,rfl⟩ := t.represent _ h
    exact ⟨u,h,(residue_eq _ _).mp e.symm⟩
  rintro ⟨u,h,e⟩
  exact mem_map.mpr ⟨_,h,((residue_eq _ _).mpr e).symm⟩

variable [Fintype V]

noncomputable def defect (S : Space V) := finrank F (high S)

/-- Rank-nullity for the quotient restricted to the actual prefix. -/
theorem defect_exact (S : Space V) : defect S + finrank F (core S) = finrank F S := by
  have e := ((additive V).mkQ.comp S.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, range_subtype, LinearMap.ker_comp, ker_mkQ,
    (equivMapOfInjective S.subtype S.subtype_injective _).finrank_eq,
    map_comap_eq, range_subtype] at e
  exact e

theorem defect_mono {S T : Space V} (e : S ≤ T) : defect S ≤ defect T :=
  finrank_mono (map_mono e : high S ≤ high T)

theorem departure {S : Space V} {p : V → F} (h : residue p ∉ high S) :
    defect (push S p) = defect S + 1 ∧ core (push S p) = core S := by
  have out : pol p ∉ S := fun m => h (mem_map.mpr ⟨_,m,rfl⟩)
  have d : defect (push S p) = defect S + 1 := by
    unfold defect
    rw [high_push, finrank_sup_span_singleton (K := F) (p := high S) (v := residue p) h]
  refine ⟨d, (Submodule.eq_of_le_of_finrank_le (show core S ≤ core (push S p) from
    inf_le_inf_right _ le_sup_left) ?_).symm⟩
  have a := defect_exact S
  have b := defect_exact (push S p)
  have c : finrank F (push S p) = finrank F S + 1 :=
    finrank_sup_span_singleton (K := F) (V := V → V → F) (p := S) (v := pol p) out
  omega

theorem recovery {S : Space V} {p : V → F} (h : residue p ∈ high S) (u : pol p ∉ S) :
    high (push S p) = high S ∧ finrank F (core (push S p)) = finrank F (core S) + 1 := by
  have e := (high_push S p).trans (sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr h))
  refine ⟨e,?_⟩
  have d : defect (push S p) = defect S := by unfold defect; rw [e]
  have a := defect_exact S
  have b := defect_exact (push S p)
  have c : finrank F (push S p) = finrank F S + 1 :=
    finrank_sup_span_singleton (K := F) (V := V → V → F) (p := S) (v := pol p) u
  omega

/-- A one-dimensional binary quotient has only one nonzero element. -/
theorem unique_residue {S : Space V} (d : defect S ≤ 1) {f g : V → F}
    (m : pol f ∈ S) (n : pol g ∈ S) (hf : ¬ Quad f) (hg : ¬ Quad g) :
    residue f = residue g := by
  have a : residue f ∈ high S := mem_map.mpr ⟨_,m,rfl⟩
  have b : residue g ∈ high S := mem_map.mpr ⟨_,n,rfl⟩
  have e := Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr a)
    (by rw [finrank_span_singleton (mt (residue_zero f).mp hf)]; exact d)
  rw [← e] at b
  obtain ⟨c,h⟩ := mem_span_singleton.mp b
  rcases (show ∀ u : F, u = 0 ∨ u = 1 by decide) c with rfl|rfl
  · rw [zero_smul] at h
    exact (hg ((residue_zero g).mp h.symm)).elim
  rwa [one_smul] at h

/-- One spare gate and no parallel realization force one high dimension,
no redundant gate budget and exactly the requested quadratic part. -/
theorem strict_one {ι : Type} {q : ι → V → F} (hq : ∀ i, Quad (q i))
    {s : ℕ} {S : Space V} (t : Trace false s S) (e : required q ≤ S)
    (budget : s ≤ finrank F (required q) + 1) (gap : ¬ Computes true q s) :
    defect S = 1 ∧ core S = required q ∧ finrank F S = s := by
  have sub : required q ≤ core S := le_inf e (span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact (mem_additive _).mpr (hq i)))
  have a := finrank_mono sub
  have b := t.bound
  have c := defect_exact S
  have nz : defect S ≠ 0 := by
    intro z
    have eq := Submodule.eq_of_le_of_finrank_le (show core S ≤ S from inf_le_left) (by omega)
    apply gap
    refine ⟨S,t.flatten ?_,e⟩
    intro f m
    rw [← eq] at m
    exact (mem_additive _).mp m.2
  exact ⟨by omega,(Submodule.eq_of_le_of_finrank_le sub (by omega)).symm,by omega⟩

end Incidence.BooleanQuadratic
