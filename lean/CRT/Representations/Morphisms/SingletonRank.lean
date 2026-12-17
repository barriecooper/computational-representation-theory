module

public import CRT.Representations.Morphisms.AffineDegree

/-! # One mass plus the span of the linear parts -/

@[expose] public section
noncomputable section
namespace Incidence.Tables.Affine
open Finsupp Module
open scoped Classical
variable {S I J k : Type} [Field k]

variable {H : Type} [AddCommGroup H] [Module Bit H]

variable [CharP k 2]

theorem bit_ext (m : Bit →₀ k) (a : mass m = 0)
    (b : linearCombination k (castBit k) m = 0) : m = 0 := by
  have eq : m = single 0 (m 0) + single 1 (m 1) := by
    ext x
    rcases (show ∀ y : Bit, y = 0 ∨ y = 1 by decide) x with h|h <;> simp [h]
  rw [eq] at a b ⊢
  simp [mass] at a
  simp at b
  simp [b] at a
  simp [a,b]

variable (b : I → Bit) (L : I → Dual Bit H)

def parts (k : Type) [Field k] [CharP k 2] (i : I) (x : H) := castBit k (L i x)

def probes (k : Type) [Field k] [CharP k 2] : Option I → H → k :=
  fun i => Option.elim i 1 (parts L k)

theorem bit_push (i : I) (m : H →₀ k) :
    linearCombination k (castBit k) (send (observe b L i) m) =
      castBit k (b i) * mass m + linearCombination k (parts L k i) m := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m n a c => rw [map_add,map_add,map_add,map_add,a,c,mul_add,add_add_add_comm]
  | single x t => simp [send,observe,parts,mass,mul_add,mul_comm]

variable [Nonempty I]

theorem singleton_kernel :
    LinearMap.ker (marginal (k := k) (observe b L)) = LinearMap.ker (test (probes L k)) := by
  apply Submodule.ext
  intro m
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    have z (i : I) : send (observe b L i) m = 0 := congrFun h i
    have a : mass m = 0 := by
      obtain ⟨i⟩ := ‹Nonempty I›
      rw [← mass_send (observe b L i),z,map_zero]
    funext j
    cases j with
    | none => exact a
    | some i =>
      have t := bit_push b L i m
      rw [z,map_zero,a,mul_zero,zero_add] at t
      exact t.symm
  intro h
  have a : mass m = 0 := congrFun h none
  funext i
  apply bit_ext
  · exact (mass_send _ _).trans a
  change linearCombination k (castBit k) (send (observe b L i) m) = 0
  rw [bit_push,a,mul_zero,zero_add]
  exact congrFun h (some i)

theorem singleton_rank [Finite H] :
    finrank k (LinearMap.range (marginal (k := k) (observe b L))) =
      1 + finrank k (Submodule.span k (Set.range (parts L k))) := by
  have h := (marginal (k := k) (observe b L)).finrank_range_add_finrank_ker
  rw [singleton_kernel] at h
  rw [Nat.add_right_cancel (h.trans (test (probes L k)).finrank_range_add_finrank_ker.symm),
    test_rank]
  have e : Set.range (probes L k) = insert 1 (Set.range (parts L k)) := by
    ext f
    constructor
    · rintro ⟨(_|i),rfl⟩
      · exact Or.inl rfl
      exact Or.inr ⟨i,rfl⟩
    rintro (rfl|⟨i,rfl⟩)
    · exact ⟨none,rfl⟩
    exact ⟨some i,rfl⟩
  have a : Disjoint (Submodule.span k ({1} : Set (H → k)))
      (Submodule.span k (Set.range (parts L k))) := by
    rw [Submodule.disjoint_def]
    intro f hf g
    have z : Submodule.span k (Set.range (parts L k)) ≤
        LinearMap.ker (LinearMap.proj (0 : H) : (H → k) →ₗ[k] k) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      simp [parts]
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hf
    have m : c * 1 = 0 := z g
    simp only [mul_one] at m
    rw [m,zero_smul]
  rw [e,Submodule.span_insert,← add_zero (finrank k _),← finrank_bot k (H → k),
    ← a.eq_bot,Submodule.finrank_sup_add_finrank_inf_eq,finrank_span_singleton one_ne_zero]

end Incidence.Tables.Affine
