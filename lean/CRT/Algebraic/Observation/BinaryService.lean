module

public import CRT.Algebraic.Observation.RingService

/-!
# Selecting an entry point over a binary interface

Transmit D bits before moving. A leaf fixes one start for every read,
while the query is still available to the subsequent program. Unused
words may alias used ports. `binary` gives the exact information price
of this interface. The encoder here has unrestricted computation.
-/

@[expose] public section

namespace Incidence.Access

open Finset Dirichlet
open scoped Classical

variable {X : Type}

/-- A padded D-bit transcript names a single starting address. Even the
adaptive program after selection may only depart from that address. -/
def Binary (d : Gauge X) (A : Network X) (D r b : ℕ) (e : ℝ) :=
  ∃ decode : Fin (2^D) → X, ∀ x, ∃ w t, Works d A {decode w} r b e x t

/-- Free encoding across a fixed-width wire is equivalent to a shared
installation of at most the alphabet size. The reverse implication uses
oneRead, since several successive letters cannot be sent. -/
theorem binary [Nonempty X] (d : Gauge X) (A : Network X) (D r : ℕ) {b : ℕ}
    (pos : 0 < b) (e : ℝ) :
    Binary d A D r b e ↔ Feasible d A Set.univ (2^D) r b e := by
  rw [install d A _ _ _ pos]
  constructor
  · rintro ⟨f,h⟩
    refine ⟨univ.image f,card_image_le.trans (by simp),fun x _ => ?_⟩
    obtain ⟨w,t,g⟩ := h x
    obtain ⟨_,s,hs,p⟩ := (oneRead d A _ _ _ _ _).mp ⟨t,g⟩
    rw [mem_singleton] at hs
    exact ⟨s,mem_image.mpr ⟨w,mem_univ _,hs.symm⟩,p⟩
  · rintro ⟨S,n,h⟩
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨s,hs,_⟩ := h x trivial
    let : Nonempty S := ⟨⟨s,hs⟩⟩
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card S ≤ Fintype.card (Fin (2^D)) by simpa using n)
    refine ⟨fun i => (Function.invFun f i).val,fun y => ?_⟩
    obtain ⟨a,ha,p⟩ := h y trivial
    refine ⟨f ⟨a,ha⟩,?_⟩
    rw [oneRead]
    exact ⟨pos,a,mem_singleton.mpr (congrArg Subtype.val
      (Function.leftInverse_invFun f.injective (⟨a,ha⟩ : S))).symm,p⟩

/-- Exact recovery with zero movement forces every graph site to occur
in the decoder image. This compares all binary selectors. -/
theorem fullAddress [Fintype X] [Nonempty X] (G : Graph X) (D : ℕ) :
    Binary G.gauge (travel G.edge) D 0 1 0 ↔ Fintype.card X ≤ 2^D := by
  rw [binary _ _ _ _ (by decide : 0 < 1)]
  have iff := G.budget (2^D) 0 0 (by decide : 0 < 1)
  rw [Nat.cast_zero] at iff
  rw [iff]
  constructor
  · rintro ⟨S,size,cov⟩
    have h : univ ⊆ S := by
      intro x _
      obtain ⟨s,hs,w⟩ := cov x
      cases w
      exact hs
    simpa using (card_le_card h).trans size
  · intro h
    exact ⟨univ,by simpa using h,fun x => ⟨x,mem_univ _,.stay ..⟩⟩

/-- At any combined radius the radial projection bounds the bits needed.
Even unlimited internal computation after selection cannot evade this test. -/
theorem Ring.wire {N C D r b e : ℕ} (pos : 0 < b)
    (h : Binary (Ring.graph N C).gauge (travel Ring.Edge) D r b e) :
    N+1 ≤ 2^D*(2*(r+e)+1) :=
  (Ring.lower pos ((binary _ _ _ _ pos _).mp h)).2

/-- A binary interface with fixed width and travel cannot reach arbitrarily
fine strip sites at fixed variation tolerance. -/
theorem Strip.wire {N D r b e : ℕ} (pos : 0 < b)
    (h : Binary (Strip.graph N).gauge (travel Strip.Edge) D r b e) :
    2^N ≤ 2^D*(2*2^(r+e)) := by
  let : Nonempty (Strip.Cell N) := ⟨Strip.root N⟩
  exact (Strip.lower pos ((binary _ _ _ _ pos _).mp h)).2

end Incidence.Access
