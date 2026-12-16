module

public import CRT.Boolean.Quadratic.Feedback
public import CRT.Boolean.Quadratic.Closure

/-!
# Exact cancellation at a selected high direction

The residue equation is evaluated on Boolean functions. It tests every
degree above two, including contributions from repeated variables.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic

open Module Submodule
variable {V : Type}

/-- Product after expanding a shared Boolean direction and using t² = t. -/
def expanded (a b t : V → F) (i j : F) :=
  a*b + t * (j • a + i • b + fun _ => i*j)

theorem expand_gate (a b t : V → F) (i j : F) :
    (a + i • t) * (b + j • t) = expanded a b t i j := by
  funext x
  exact (show ∀ a b t i j : F, (a+i*t)*(b+j*t) =
    a*b+t*(j*a+i*b+i*j) by decide) (a x) (b x) (t x) i j

/-- Changing the lift by a currently available quadratic changes the
coordinates of both operands, without changing their product. -/
theorem change_lift (a b t r : V → F) (i j : F) :
    expanded (a + i • r) (b + j • r) (t+r) i j = expanded a b t i j := by
  rw [← expand_gate, ← expand_gate, smul_add, smul_add,
    add_add_add_comm a, add_add_add_comm b, twice, twice, add_zero, add_zero]

variable [AddCommGroup V]

theorem push_core {S : Space V} {t : V → F} (m : pol t ∈ S)
    (u : ∀ f, pol f ∈ S → ¬ Quad f → residue f = residue t)
    {f : V → F} (h : pol f ∈ S) : ∃ a, pol a ∈ core S ∧ ∃ i : F, f = a + i • t := by
  by_cases k : Quad f
  · exact ⟨f,⟨h,(mem_additive _).mpr k⟩,0,by simp⟩
  refine ⟨f+t,⟨by rw [map_add]; exact S.add_mem h m,
    (mem_additive _).mpr ((residue_eq _ _).mp (u f h k))⟩,1,?_⟩
  rw [one_smul,add_assoc,twice,add_zero]

/-- The quadratic recovery equation, with the correction bit recording
whether the output must be XORed with the high pivot. -/
theorem cancel_bit (a b t : V → F) (i j c : F) :
    Quad ((a+i • t)*(b+j • t) + c • t) ↔
    residue (expanded a b t i j) = c • residue t := by
  rw [expand_gate, ← residue_eq]
  simp only [residue, map_smul]

variable [Fintype V]

/-- Only the quadratic prefix and one actually available high pivot are
needed to test every possible next class. -/
theorem recovery_test {S : Space V} {t : V → F} (m : pol t ∈ S)
    (n : ¬ Quad t) (d : defect S ≤ 1) (p : V → F) :
    (∃ f g, pol f ∈ S ∧ pol g ∈ S ∧ p = f*g ∧ residue p ∈ high S) ↔
    ∃ a b, pol a ∈ core S ∧ pol b ∈ core S ∧ ∃ i j c : F,
      p = expanded a b t i j ∧ residue p = c • residue t := by
  have u := fun f h k => unique_residue d (f := f) h m k n
  constructor
  · rintro ⟨f,g,hf,hg,rfl,hp⟩
    obtain ⟨a,ha,i,rfl⟩ := push_core m u hf
    obtain ⟨b,hb,j,rfl⟩ := push_core m u hg
    have e : residue t ∈ high S := mem_map.mpr ⟨_,m,rfl⟩
    have eq := Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr e)
      (by rw [finrank_span_singleton (mt (residue_zero t).mp n)]; exact d)
    rw [← eq] at hp
    obtain ⟨c,hc⟩ := mem_span_singleton.mp hp
    exact ⟨a,b,ha,hb,i,j,c,expand_gate _ _ _ _ _,hc.symm⟩
  rintro ⟨a,b,ha,hb,i,j,c,rfl,hc⟩
  refine ⟨a+i • t,b+j • t,?_,?_,(expand_gate _ _ _ _ _).symm,?_⟩
  · rw [map_add,map_smul]; exact S.add_mem ha.1 (S.smul_mem _ m)
  · rw [map_add,map_smul]; exact S.add_mem hb.1 (S.smul_mem _ m)
  rw [hc]
  exact (high S).smul_mem _ (mem_map.mpr ⟨_,m,rfl⟩)

end Incidence.BooleanQuadratic
