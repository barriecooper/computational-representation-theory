module

public import CRT.Representations.Morphisms.PortImage

/-! # Boundary intersections and empty substitution sets -/

@[expose] public section
noncomputable section
namespace Incidence.RootedPorts
open Tables
variable {V W k : Type} [Field k] (P : RootedPorts V) (Q : RootedPorts W)

def AffinePull (b : (W → k) →ₗ[k] (V → k)) :=
  ∃ m : Substitution P Q →₀ k, mass m = 1 ∧ linearize P Q m = b

theorem affine_iff (h : P.outputCount ≠ 0) (b : (W → k) →ₗ[k] (V → k)) :
    AffinePull P Q b ↔ InSpan P Q b ∧ Boundary P Q b := by
  unfold InSpan
  rw [← Finsupp.range_linearCombination]
  constructor
  · rintro ⟨m,z,rfl⟩
    have eq : P.outputCount = Q.outputCount := by
      by_contra n
      have := incompatible n
      have a : m = 0 := by ext f; exact isEmptyElim f
      rw [a,map_zero] at z
      exact zero_ne_one z
    exact ⟨⟨m,rfl⟩,(boundary_iff m eq).mpr (.inr z)⟩
  · rintro ⟨⟨m,rfl⟩,a⟩
    exact ⟨m,((boundary_iff m a.choose).mp a).resolve_left h,rfl⟩

theorem empty_image (a : IsEmpty (Substitution P Q)) (b : (W → k) →ₗ[k] (V → k)) :
    InSpan P Q b ↔ b = 0 := by
  unfold InSpan
  rw [← Finsupp.range_linearCombination]
  constructor
  · rintro ⟨m,rfl⟩
    have z : m = 0 := by ext f; exact isEmptyElim f
    rw [z,map_zero]
  · rintro rfl
    exact ⟨0,map_zero _⟩

theorem no_outputs (a : P.outputCount = 0) (b : Q.outputCount = 0)
    (f : (W → k) →ₗ[k] (V → k)) : Boundary P Q f :=
  ⟨a.trans b.symm,fun j => by have := j.isLt; omega⟩

theorem boundary_test (e : P.outputCount = Q.outputCount) {edge : V → V → Prop}
    (t : Tree P.bag edge Set.univ) (r : Rows V W k) :
    InSpan P Q (operator r) ∧ Boundary P Q (operator r) ↔
      Supported (Extends P Q) r ∧ (∀ i j, edge i j → gap P Q i j r = 0) ∧
        (P.outputCount = 0 ∨ ∀ v, mass (r v) = 1) := by
  constructor
  · rintro ⟨h,b⟩
    obtain ⟨a,g⟩ := (image_iff P Q e t r).mp h
    refine ⟨a,g,?_⟩
    obtain ⟨m,rfl⟩ := (span_iff r).mp h
    rw [operator_rows] at b
    exact ((boundary_iff m e).mp b).imp_right fun z v => (rows_mass m v).trans z
  · rintro ⟨a,g,z⟩
    have h := (image_iff P Q e t r).mpr ⟨a,g⟩
    refine ⟨h,?_⟩
    obtain ⟨m,rfl⟩ := (span_iff r).mp h
    rw [operator_rows,boundary_iff m e]
    by_cases n : P.outputCount = 0
    · exact .inl n
    let v := P.output ⟨0,Nat.pos_of_ne_zero n⟩
    exact .inr ((rows_mass m v).symm.trans (z.resolve_left n v))

end Incidence.RootedPorts
