module

public import CRT.Representations.Diagrams.Jet
public import CRT.Representations.Diagrams.Closing

/-! # A moving state in all its closing contexts

The coefficient criterion applies whenever the chosen free wire has the
stated dual-number coordinates and the generators have the specified jets.
No linear change of basis between the fibres is silently assumed.
-/

@[expose] public section
noncomputable section
namespace Incidence.Diagrams

/-- The pairing-only calculus uses all states and no extra unary effects. -/
def pairedModel {R X I : Type} [CommRing R] [AddCommGroup X] [Module R X]
    (B : I → X →ₗ[R] X →ₗ[R] R) : Model R X I Empty X :=
  ⟨id, B, Empty.elim⟩

/-- Over any commutative ring the one-wire test reduces to supplied pairings. -/
theorem pairing_test {R X I : Type} [CommRing R] [AddCommGroup X] [Module R X]
    (B : I → X →ₗ[R] X →ₗ[R] R) (s : ∀ i x y, B i x y = B i y x) (z : X) :
    Same (pairedModel B) (.put z) .zero ↔ ∀ i w, B i z w = 0 := by
  rw [state_iff (M := pairedModel B) s Function.surjective_id]
  exact ⟨fun h => h.1, fun h => ⟨h,fun j => j.elim⟩⟩

/-- A test on generators for lifting a state invisibly in *every* diagram.
The coordinate hypothesis only asks that each possible probe can be written
with a constant part and a correction. -/
theorem Jet.contexts {k V X I : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup X] [Module (DualNumber k) X]
    (B D : I → V →ₗ[k] V →ₗ[k] k)
    (T : I → X →ₗ[DualNumber k] X →ₗ[DualNumber k] DualNumber k)
    (s : ∀ i x y, T i x y = T i y x)
    (lift : V → V → X) (all : ∀ y, ∃ w v, y = lift w v)
    (e : ∀ i z u w v, T i (lift z u) (lift w v) = pairing B D i z u w v)
    (z : LinearMap.ker (combined B)) :
    (∃ u, Same (pairedModel T) (.put (lift z u)) .zero) ↔
      obstruction (combined B) (combined D) z = 0 := by
  rw [← lift_iff]
  apply exists_congr
  intro u
  rw [paired, pairing_test T s]
  constructor
  · intro h i w v
    rw [← e, h]
  · intro h i y
    obtain ⟨w,v,rfl⟩ := all y
    rw [e,h]

end Incidence.Diagrams
