module

public import CRT.Representations.Diagrams.Radical

/-! # Closing an arrow inside a diagram

A single syntactic occurrence may sit inside a sum with a constant diagram.
Compare with the same context filled with zero, so the constant cancels.
-/

@[expose] public section
noncomputable section
namespace Incidence.Diagrams
open scoped TensorProduct
open TensorProduct
variable {k S I J W U : Type} [CommRing k] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U] {a b c d : Port}
  {M : Model k S I J W} {N : Model k S I J U} {q : W →ₗ[k] U}

/-- One hole under arbitrary compatible sequential, parallel and linear operations. -/
inductive Around {k S I J : Type} {a b : Port} :
    {c d : Port} → (Term k S I J a b → Term k S I J c d) → Prop
  | hole : Around (fun f => f)
  | pre {p c d : Port} {C : Term k S I J a b → Term k S I J c d}
      (h : Around C) (g : Term k S I J p c) : Around (fun f => g.seq (C f))
  | post {p c d : Port} {C : Term k S I J a b → Term k S I J c d}
      (h : Around C) (g : Term k S I J d p) : Around (fun f => (C f).seq g)
  | left {p r c d : Port} {C : Term k S I J a b → Term k S I J c d}
      (h : Around C) (g : Term k S I J p r) : Around (fun f => g.par (C f))
  | right {p r c d : Port} {C : Term k S I J a b → Term k S I J c d}
      (h : Around C) (g : Term k S I J p r) : Around (fun f => (C f).par g)
  | scale {c d : Port} {C : Term k S I J a b → Term k S I J c d}
      (h : Around C) (t : k) : Around (fun f => Term.scale t (C f))
  | plus {c d : Port} {C : Term k S I J a b → Term k S I J c d}
      (h : Around C) (g : Term k S I J c d) : Around (fun f => (C f).add g)
  | more {c d : Port} {C : Term k S I J a b → Term k S I J c d}
      (h : Around C) (g : Term k S I J c d) : Around (fun f => g.add (C f))

/-- Plugging respects equality of linear maps. -/
theorem Around.plug {C : Term k S I J a b → Term k S I J c d}
    (h : Around C) {f g} (e : M.run f = M.run g) : M.run (C f) = M.run (C g) := by
  induction h with
  | hole => exact e
  | pre _ _ ih | post _ _ ih | left _ _ ih | right _ _ ih | scale _ _ ih | plus _ _ ih | more _ _ ih => simp only [Model.run, ih]

/-- Compare scalar answers after plugging into every permitted closing diagram. -/
def Same (M : Model k S I J W) (f g : Term k S I J a b) : Prop :=
  ∀ C : Term k S I J a b → Term k S I J .unit .unit, Around C →
    M.run (C f) 1 = M.run (C g) 1

/-- Equal compressed arrows remain indistinguishable even with ancillary wires. -/
theorem Respects.sound (h : Respects M N q) {f g : Term k S I J a b}
    (e : N.run f = N.run g) : Same M f g := by
  intro C hC
  exact (h.square (C f) 1).trans
    ((LinearMap.congr_fun (hC.plug e) 1).trans (h.square (C g) 1).symm)

/-- A pair test with its second argument supplied as a state. -/
def probe (i : I) (x : S) : Term k S I J .wire .unit :=
  Term.pad.seq ((Term.par (.put x) .ident).seq (.seq .swap (.test i)))

/-- The probe implements the corresponding linear functional. -/
theorem probe_apply (M : Model k S I J W) (i : I) (x : S) (z : W) :
    M.run (probe i x) z = M.form i z (M.state x) := by
  change M.form i z ((1 : k) • M.state x) = _
  rw [one_smul]

/-- Testing a single state already has an exact answer over rings, even without
a perfect duality on tensor powers. -/
theorem state_iff (s : M.Symmetric) (p : Function.Surjective M.state) (x : S) :
    Same M (.put x) .zero ↔ M.state x ∈ M.rad := by
  constructor
  · intro h
    have detect (g : Term k S I J .wire .unit) : M.run g (M.state x) = 0 := by
      have e := h _ (.post .hole g)
      change M.run g ((1 : k) • M.state x) = M.run g 0 at e
      rwa [one_smul, map_zero] at e
    refine ⟨fun i y => ?_, fun j => detect (.read j)⟩
    obtain ⟨t,rfl⟩ := p y
    rw [← probe_apply]
    apply detect
  · intro h
    apply (M.respects M.rad s le_rfl).sound
    apply LinearMap.ext
    intro r
    change r • M.rad.mkQ (M.state x) = (0 : W ⧸ M.rad)
    rw [show M.rad.mkQ (M.state x) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr h,
      smul_zero]

end Incidence.Diagrams
