module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Which locally invisible states survive ambient tests?

A state on the subspace may be tested either against local vectors or against
arbitrary supplied ambient vectors. On the local radical an ambient tester
depends only on its class modulo the subspace. This comparison uses just the
left radicals and does not need symmetry, dimension bounds or finiteness of
the menu. The recovered space is the image in the family of quotient duals.
-/

@[expose] public section
noncomputable section
namespace Incidence.Diagrams.Ambient

variable {k V I : Type} [Field k] [AddCommGroup V] [Module k V]
  (B : I → V →ₗ[k] V →ₗ[k] k) (W : Submodule k V)

/-- Supply the second argument externally, leaving a unary effect on the wire. -/
def probe (p : I × V) : W →ₗ[k] k := ((B p.1).flip p.2).comp W.subtype

/-- Implementation of an ambient probe on the same wire. -/
theorem probe_apply (p : I × V) (z : W) : probe B W p z = B p.1 z p.2 := rfl

/-- States invisible to every internally supplied second argument. -/
def localRad : Submodule k W where
  carrier := {z | ∀ i (w : W), B i z w = 0}
  zero_mem' := by intro i w; simp
  add_mem' := by intro x y hx hy i w; simp [hx i w, hy i w]
  smul_mem' := by intro c x hx i w; simp [hx i w]

/-- Criterion in the original ambient coordinates. -/
theorem mem_localRad (z : W) : z ∈ localRad B W ↔ ∀ i (w : W), B i z w = 0 := Iff.rfl

/-- What remains invisible even with every ambient tester available. -/
def persistent : Submodule k (localRad B W) where
  carrier := {z | ∀ i v, B i z.val v = 0}
  zero_mem' := by intro i v; simp
  add_mem' := by intro x y hx hy i v; simp [hx i v, hy i v]
  smul_mem' := by intro c x hx i v; simp [hx i v]

/-- On a locally invisible state, persistence means precisely that every
additional unary effect vanishes. -/
theorem mem_persistent (z : localRad B W) :
    z ∈ persistent B W ↔ ∀ p, probe B W p z = 0 :=
  ⟨fun h p => h p.1 p.2, fun h i v => h (i,v)⟩

/-- Passage to ambient coordinates identifies the persistent subspace with
the intersection of the wire and the ambient radical. -/
theorem intersection (z : V) :
    z ∈ (persistent B W).map (W.subtype.comp (localRad B W).subtype) ↔
      z ∈ W ∧ ∀ i v, B i z v = 0 := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.val.property, hw⟩
  · rintro ⟨hz, h⟩
    exact ⟨⟨⟨z,hz⟩, fun i w => h i w⟩, h, rfl⟩

/-- The functional of each external class, varying linearly in the local state. -/
def reveal : localRad B W →ₗ[k] I → (V ⧸ W) →ₗ[k] k where
  toFun z i := W.liftQ (B i z.val) (fun w hw => z.property i ⟨w,hw⟩)
  map_add' x y := by
    ext i v
    change B i (x.val.val + y.val.val) v = B i x.val v + B i y.val v
    rw [map_add, LinearMap.add_apply]
  map_smul' c x := by
    ext i v
    change B i (c • x.val.val) v = c • B i x.val v
    rw [map_smul, LinearMap.smul_apply]

/-- Evaluation on any representative is the installed scalar experiment. -/
theorem reveal_apply (z : localRad B W) (i : I) (v : V) :
    reveal B W z i (W.mkQ v) = probe B W (i,v) z := rfl

/-- No extra directions are lost in replacing ambient vectors by cosets. -/
theorem ker_reveal : LinearMap.ker (reveal B W) = persistent B W := by
  ext z
  rw [LinearMap.mem_ker, mem_persistent]
  constructor
  · intro h p
    rw [← reveal_apply B W z p.1 p.2, h]
    rfl
  · intro h
    ext i v
    exact h (i,v)

/-- The quotient recovered by the enlarged menu is exactly its response image. -/
def recovered : (localRad B W ⧸ persistent B W) ≃ₗ[k] LinearMap.range (reveal B W) :=
  (Submodule.quotEquivOfEq _ _ (ker_reveal B W).symm).trans
    (reveal B W).quotKerEquivRange

end Incidence.Diagrams.Ambient
