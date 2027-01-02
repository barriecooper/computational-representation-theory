module

public import CRT.Representations.Diagrams.Closing
public import CRT.Representations.Diagrams.Ambient
public import CRT.Representations.Diagrams.Installation

/-! # Additional effects on the very same wire

The internal states and pairings are fixed. Installed unary effects restrict
the compression kernel. Their full scalar behaviour on old invisible states
is exactly the information priced by the installation theorem.
-/

@[expose] public section
noncomputable section
namespace Incidence.Diagrams
variable {k V I J : Type} [Field k] [AddCommGroup V] [Module k V]
  (B : I → V →ₗ[k] V →ₗ[k] k) (W : Submodule k V)
  (f : J → W →ₗ[k] k)

namespace Ambient

/-- Keep the internal pairings and add just the selected unary experiments. -/
def extend : Model k W I J W where
  state := id
  form i := LinearMap.mk₂ k (fun x y : W => B i x y)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  unary := f

variable (s : ∀ i x y, B i x y = B i y x)
include s

/-- The old compression works unchanged exactly when all new rows vanish
on the old radical. -/
theorem retains :
    (∃ N : Model k W I J (W ⧸ localRad B W),
      Respects (extend B W f) N (localRad B W).mkQ) ↔
    ∀ z : localRad B W, ∀ j, f j z = 0 := by
  rw [(extend B W f).descends _ (fun i x y => s i x y)]
  exact ⟨fun h z => (h z.property).2, fun h x hx => ⟨hx,h ⟨x,hx⟩⟩⟩

/-- A complete state test in the enlarged calculus, including joint contexts. -/
theorem enlarged (z : W) :
    Same (extend B W f) (.put z) .zero ↔ z ∈ localRad B W ∧ ∀ j, f j z = 0 :=
  state_iff (M := extend B W f) (fun i x y => s i x y) Function.surjective_id z

/-- Supplying every ambient direction recovers exactly the quotient by persistence. -/
theorem ambient_kernel (z : localRad B W) :
    Same (extend B W (probe B W)) (.put z.val) .zero ↔ z ∈ persistent B W := by
  rw [enlarged B W _ s, mem_persistent]
  exact and_iff_right z.property

/-- The service criterion on a selected collection of labels. Exactly the same
old invisible states remain indistinguishable from zero as with the full menu. -/
theorem service (t : Finset J) :
    Installation.Serves (fun j => (f j).comp (localRad B W).subtype) t ↔
    ∀ z : localRad B W,
      Same (extend B W (fun j : t => f j)) (.put z.val) .zero →
      Same (extend B W f) (.put z.val) .zero := by
  constructor
  · intro h z hz
    rw [enlarged B W _ s] at hz ⊢
    refine ⟨z.property,fun j => ?_⟩
    simpa using h z 0 (fun i hi => by simpa using hz.2 ⟨i,hi⟩) j
  · intro h x y he j
    have hz := h (x-y) ((enlarged B W _ s _).mpr
      ⟨(x-y).property,fun i => by
        change f i (x.val - y.val) = 0
        rw [map_sub, sub_eq_zero]
        exact he i i.property⟩)
    have hh := ((enlarged B W f s _).mp hz).2 j
    change f j (x.val - y.val) = 0 at hh
    rwa [map_sub, sub_eq_zero] at hh

end Ambient
end Incidence.Diagrams
