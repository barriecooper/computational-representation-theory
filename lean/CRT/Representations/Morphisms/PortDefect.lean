module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import CRT.Representations.Morphisms.PortSingleton

/-! # From individual tests to the obstruction on whole intersections -/

@[expose] public section
noncomputable section
namespace Incidence.RootedPorts
open Tables
variable {V W k : Type} [Field k] (P : RootedPorts V) (Q : RootedPorts W)

def realization : Rows V W k →ₗ[k] ((W → k) →ₗ[k] (V → k)) where
  toFun := operator
  map_add' := by intro r s; apply LinearMap.ext; intro x; funext v; simp [operator]
  map_smul' := by intro a r; apply LinearMap.ext; intro x; funext v; simp [operator]

def tests : Submodule k (Rows V W k) where
  carrier := {r | Tested P Q r}
  zero_mem' := by
    refine ⟨fun _ _ h => (h rfl).elim,fun _ _ => rfl,?_⟩
    intro n x
    rw [show operator (0 : Rows V W k) = 0 from map_zero realization]
    simp
  add_mem' := by
    intro r s a b
    refine ⟨?_,?_,?_⟩
    · intro i w h
      by_cases e : r i w = 0
      · exact b.support i w (by simpa [e] using h)
      exact a.support i w e
    · intro i j
      simp only [Pi.add_apply,map_add,a.uniform i j,b.uniform i j]
    · intro n x
      have t : operator (r + s) = operator r + operator s := map_add realization r s
      simp [t,a.commute n x,b.commute n x]
  smul_mem' := by
    intro c r a
    refine ⟨?_,?_,?_⟩
    · intro i w h
      exact a.support i w (fun e => h (by simp [e]))
    · intro i j
      simp only [Pi.smul_apply,map_smul,a.uniform i j]
    · intro n x
      have t : operator (c • r) = c • operator r := map_smul realization c r
      simp [t,a.commute n x]

abbrev Ambient (k : Type) [Field k] := Rows V W k ⧸ LinearMap.range (rows (k := k) P Q)

def obstruction : Rows V W k →ₗ[k] Ambient P Q k :=
  (LinearMap.range (rows (k := k) P Q)).mkQ

/-- Image of the individual tests in the ambient cokernel. -/
def defect : Submodule k (Ambient P Q k) := (tests P Q).map (obstruction P Q)

theorem obstruction_zero (r : Rows V W k) :
    obstruction P Q r = 0 ↔ InSpan P Q (operator r) := by
  rw [obstruction,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,span_iff]

def separator (i j : V) : Ambient P Q k →ₗ[k] (Shared P (W := W) i j →₀ k) :=
  (LinearMap.range (rows (k := k) P Q)).liftQ (gap P Q i j) (by
    rintro _ ⟨m,rfl⟩
    exact gap_zero P Q m i j)

theorem separator_apply (r : Rows V W k) (i j : V) :
    separator P Q i j (obstruction P Q r) = gap P Q i j r := rfl

theorem detected (e : P.outputCount = Q.outputCount) {edge : V → V → Prop}
    (t : Tree P.bag edge Set.univ) (z : Ambient P Q k) (a : z ∈ defect P Q) :
    z = 0 ↔ ∀ i j, edge i j → separator P Q i j z = 0 := by
  obtain ⟨r,h,rfl⟩ := a
  rw [obstruction_zero,image_iff P Q e t]
  exact and_iff_right (show Tested P Q r from h).support

def differences (edge : V → V → Prop) : Rows V W k →ₗ[k]
    (∀ p : {p : V × V // edge p.1 p.2}, Shared P (W := W) p.val.1 p.val.2 →₀ k) :=
  LinearMap.pi fun p => gap P Q p.val.1 p.val.2

theorem exact_on_tree (e : P.outputCount = Q.outputCount) {edge : V → V → Prop}
    (t : Tree P.bag edge Set.univ) :
    LinearMap.range (rows (k := k) P Q) =
      tests P Q ⊓ LinearMap.ker (differences P Q edge) := by
  ext r
  rw [← span_iff,Submodule.mem_inf,LinearMap.mem_ker]
  constructor
  · intro h
    refine ⟨tested P Q r h,?_⟩
    obtain ⟨m,rfl⟩ := (span_iff r).mp h
    exact funext fun p => gap_zero P Q m p.val.1 p.val.2
  · rintro ⟨a,b⟩
    exact (image_iff P Q e t r).mpr ⟨(show Tested P Q r from a).support,
      fun i j l => congrFun b ⟨(i,j),l⟩⟩

end Incidence.RootedPorts
