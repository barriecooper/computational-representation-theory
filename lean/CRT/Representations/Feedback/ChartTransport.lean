module

public import CRT.Representations.Feedback.SiteCover

/-!
# Moving a complete computation between joint covers

Start with `carry`. Every matching family moves by port-preserving restriction
on the assembled diagram and redistribution to all target copies. When a
refinement is available this is the local pull. The last results compare
resource bounds for a specified realisation, independently of invertibility.
-/

@[expose] public section

namespace Incidence.SiteCover

variable {S : Signature} {A B T : Presentation S} {I J K : Type*} {M : Model S}
  (C : SiteCover A I) (D : SiteCover B J) (E : SiteCover T K)
  (f : Hom B.toDiagram A.toDiagram)

/-- Global redistribution is allowed here. No locality or price follows from gluing. -/
def carry (x : C.Matching M) : D.Matching M := D.split ((C.join x).restrict f)

/-- Assembly after a change of chart remembers every gate, including its hidden choices. -/
theorem assembled (x : C.Matching M) :
    D.join (C.carry D f x) = (C.join x).restrict f :=
  (D.descent M).left_inv _

/-- Parent charts suffice if they contain every mapped copy and gate. -/
theorem local_carry (R : C.Refinement D f) (x : C.Matching M) :
    C.carry D f x = C.pull D R x := by
  apply (D.descent M).symm.injective
  exact (C.assembled D f x).trans (C.naturality D R x).symm

/-- An intermediate cover can redistribute to different owners without changing the result. -/
theorem stages (g : Hom T.toDiagram B.toDiagram) (x : C.Matching M) :
    D.carry E g (C.carry D f x) = C.carry E (f.comp g) x := by
  change E.split ((D.join (C.carry D f x)).restrict g) = _
  rw [assembled]
  rfl

/-- A right inverse on syntax recovers the entire original matching family.
Apply in both directions for an isomorphism. -/
theorem back (g : Hom A.toDiagram B.toDiagram) (h : f.comp g = Hom.id _)
    (x : C.Matching M) : D.carry C g (C.carry D f x) = x := by
  rw [C.stages D C f g, h]
  unfold carry
  rw [Assignment.restrict_id]
  exact (C.descent M).right_inv x

/-- Peak local slots, additive interface charges and additive address work.
Use the componentwise product order. The stages release their scratch. -/
abbrev Resources := ℕ × ℕ × ℕ

/-- Serial stages reuse capacity. Include any data retained across stages in
both simultaneous live counts. -/
def serial (a b : Resources) : Resources :=
  (max a.1 b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- Budget maps compose by concatenating the two realisations. -/
theorem successive (a b c : Resources) : serial (serial a b) c = serial a (serial b c) := by
  simp [serial, max_assoc, Nat.add_assoc]

/-- Relaxing both caps retains each earlier witness. -/
theorem relax {a b c d : Resources} (h : a ≤ b) (k : c ≤ d) :
    serial a c ≤ serial b d :=
  ⟨max_le_max h.1 k.1, Nat.add_le_add h.2.1 k.2.1, Nat.add_le_add h.2.2 k.2.2⟩

/-- Fix the request by specifying admissible assignments (including boundary
values and allowed information) and the readout. For a chosen implementation
check its actual charge against the old run plus the adapter. -/
theorem affordable {O : Type*} (x : C.Matching M)
    (P : Assignment A M → Prop) (Q : Assignment B M → Prop)
    (r : Assignment A M → O) (s : Assignment B M → O)
    (ports : ∀ a, P a → Q (a.restrict f) ∧ s (a.restrict f) = r a)
    (old : C.Matching M → Resources) (new : D.Matching M → Resources)
    (budget extra : Resources) (ok : P (C.join x)) (fits : old x ≤ budget)
    (cost : new (C.carry D f x) ≤ serial (old x) extra) :
    Q (D.join (C.carry D f x)) ∧ s (D.join (C.carry D f x)) = r (C.join x) ∧
      new (C.carry D f x) ≤ serial budget extra := by
  rw [assembled]
  exact ⟨(ports _ ok).1, (ports _ ok).2, cost.trans (relax fits le_rfl)⟩

end Incidence.SiteCover
