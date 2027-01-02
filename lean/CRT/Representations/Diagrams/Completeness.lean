module

public import CRT.Representations.Diagrams.Ideal
public import CRT.Representations.Diagrams.Separation

/-! # Contextual completeness and the largest proper ideal

First test any compatible interpretation with all preparations and enough
effects on its target. Then discharge these requirements on the common
radical quotient. No rigidity or trace is used.
-/

@[expose] public section
noncomputable section
namespace Incidence.Diagrams
open scoped TensorProduct
open TensorProduct
variable {k S I J W U : Type} [Field k] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U] {a b c d : Port}
  {M : Model k S I J W} {N : Model k S I J U} {q : W →ₗ[k] U}

section
variable [FiniteDimensional k U]

/-- A single input preparation and a single output test suffice to compare maps.
They can themselves be sums of products. -/
theorem Respects.compare (h : Respects M N q) (p : Function.Surjective N.state)
    (r : ∀ z ∈ N.rad, z = 0) (f g : Term k S I J a b)
    (e : ∀ (x : Term k S I J .unit a) (y : Term k S I J b .unit),
      M.run ((x.seq f).seq y) 1 = M.run ((x.seq g).seq y) 1) :
    N.run f = N.run g := by
  apply LinearMap.ext
  intro u
  obtain ⟨x,rfl⟩ := Model.prepare p a u
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro l
  obtain ⟨y,rfl⟩ := Model.observe p r b l
  rw [map_sub, sub_eq_zero]
  exact (h.square ((x.seq f).seq y) 1).symm.trans
    ((e x y).trans (h.square ((x.seq g).seq y) 1))

/-- Complete test for agreement in all scalar contexts, including ancillas. -/
theorem Respects.complete (h : Respects M N q) (p : Function.Surjective N.state)
    (r : ∀ z ∈ N.rad, z = 0) (f g : Term k S I J a b) :
    Same M f g ↔ N.run f = N.run g :=
  ⟨fun e => h.compare p r f g fun x y => e _ ((Around.hole.pre x).post y),h.sound⟩

/-- A detectable arrow in an ideal forces the entire category into it. -/
theorem Respects.maximal (h : Respects M N q) (p : Function.Surjective N.state)
    (r : ∀ z ∈ N.rad, z = 0) {L : Family M} (hl : L.Proper)
    {f : Term k S I J a b} (hf : L.has f) : N.run f = 0 := by
  apply h.compare p r f .zero
  intro x y
  rw [Family.vanish hl hf x y]
  change 0 = M.run y 0
  exact (map_zero _).symm

end

namespace Model
variable [FiniteDimensional k W] (s : M.Symmetric) (p : Function.Surjective M.state)

/-- The most that can be discarded without collapsing the unit. -/
def invisible (s : M.Symmetric) : Family M :=
  (M.respects M.rad s le_rfl).kernel M.rad.mkQ_surjective

include p in
/-- Two generated arrows have the same observations precisely when their
difference belongs to the kernel of compression. -/
theorem contextual (s : M.Symmetric) (f g : Term k S I J a b) :
    Same M f g ↔ (M.invisible s).has (.add f (.scale (-1) g)) := by
  rw [(M.respects M.rad s le_rfl).complete (M.rad.mkQ_surjective.comp p) (M.separated s)]
  change _ ↔ (M.compression s).run f + (-1 : k) • (M.compression s).run g = 0
  rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero]

include p in
/-- Test for invisibility itself, with no separation premise. -/
theorem killed (s : M.Symmetric) (f : Term k S I J a b) :
    Same M f .zero ↔ (M.invisible s).has f :=
  (M.respects M.rad s le_rfl).complete (M.rad.mkQ_surjective.comp p) (M.separated s) f .zero

include p in
/-- The kernel is proper and contains every proper tensor ideal, at all arities. -/
theorem largest (s : M.Symmetric) :
    (M.invisible s).Proper ∧ ∀ L : Family M, L.Proper →
      ∀ {a b} (f : Term k S I J a b), L.has f → (M.invisible s).has f :=
  ⟨(M.respects M.rad s le_rfl).proper M.rad.mkQ_surjective,
    fun _ h _ _ _ hf => (M.respects M.rad s le_rfl).maximal
      (M.rad.mkQ_surjective.comp p) (M.separated s) h hf⟩

end Model
end Incidence.Diagrams
