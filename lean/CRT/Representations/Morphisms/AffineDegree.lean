module

public import CRT.Representations.Morphisms.SquarefreeTests
public import CRT.Representations.Morphisms.AffineSigns

/-! # The degree filtration on modular observations -/

@[expose] public section
noncomputable section
namespace Incidence.Tables.Affine
open Finsupp Module
open scoped Classical
variable {S I J k : Type} [Field k]

variable {H : Type} [AddCommGroup H] [Module Bit H]

variable {V W : Type}

def bits (V : Type) : (V → Bit) ≃ Set V where
  toFun x := {v | x v = 1}
  invFun U v := if v ∈ U then 1 else 0
  left_inv x := funext fun v => by
    rcases (show ∀ y : Bit, y = 0 ∨ y = 1 by decide) (x v) with h|h <;> simp [h]
  right_inv U := by ext; simp

def coordinates (c : H ≃ₗ[Bit] (V → Bit)) := c.toEquiv.trans (bits V)

def degree (k : Type) [Field k] (e : S ≃ Set V) (n : ℕ) :=
  Submodule.span k (mono k e '' {U | U.ncard ≤ n})

variable [Finite V]

omit [Finite V] in
theorem mul_degree {e : S ≃ Set V} {f g : S → k} {m n : ℕ}
    (a : f ∈ degree k e m) (b : g ∈ degree k e n) : f * g ∈ degree k e (m+n) := by
  induction a using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h l => rw [add_mul]; exact Submodule.add_mem _ h l
  | smul c _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  | mem x hx =>
    obtain ⟨U,u,rfl⟩ := hx
    induction b using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h l => rw [mul_add]; exact Submodule.add_mem _ h l
    | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
    | mem y hy =>
      obtain ⟨W,w,rfl⟩ := hy
      rw [square]
      exact Submodule.subset_span ⟨_,(Set.ncard_union_le U W).trans (Nat.add_le_add u w),rfl⟩

omit [Finite V] in
theorem const_degree (e : S ≃ Set V) (n : ℕ) (z : k) : (fun _ => z) ∈ degree k e n := by
  have h : mono k e ∅ ∈ degree k e n := Submodule.subset_span ⟨∅,by simp,rfl⟩
  convert (degree k e n).smul_mem z h using 1
  ext
  simp [mono]

variable [CharP k 2]

def castBit (k : Type) [Field k] [CharP k 2] : Bit →+* k := ZMod.castHom (dvd_refl 2) k

theorem affine_degree (c : H ≃ₗ[Bit] (V → Bit)) (b : Bit) (L : Dual Bit H) :
    (fun x => castBit k (b + L x)) ∈ degree k (coordinates c) 1 := by
  let _ := Fintype.ofFinite V
  let a (v : V) := L (c.symm (Pi.single v 1))
  have eval (x : H) : L x = ∑ v, c x v * a v := by
    have e : ∑ v, c x v • Pi.single v (1 : Bit) = c x := by
      ext w
      simp [Finset.sum_apply,Pi.single_apply]
    calc
      _ = L (c.symm (∑ v, c x v • Pi.single v (1 : Bit))) := by rw [e,c.symm_apply_apply]
      _ = _ := by simp [map_sum,a]
  have eq : (fun x => castBit k (b + L x)) =
      (fun _ => castBit k b) + ∑ v, castBit k (a v) • mono k (coordinates c) {v} := by
    funext x
    simp only [eval,map_add,map_sum,map_mul,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    have h : mono k (coordinates c) {v} x = castBit k (c x v) := by
      have m : v ∈ coordinates c x ↔ c x v = 1 := Iff.rfl
      rcases (show ∀ y : Bit, y = 0 ∨ y = 1 by decide) (c x v) with h|h <;>
        simp [mono,m,h]
    rw [h,smul_eq_mul,mul_comm]
  rw [eq]
  refine Submodule.add_mem _ (const_degree _ _ _) (Submodule.sum_mem _ fun v _ => ?_)
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨{v},by simp,rfl⟩)

theorem product_degree {Y : Type} [AddCommGroup Y] [Module Bit Y]
    (c : H ≃ₗ[Bit] (V → Bit)) (d : Y ≃ₗ[Bit] (W → Bit))
    (b : Y) (L : H →ₗ[Bit] Y) (U : Set W) (h : U.Finite) :
    (fun x => mono k (coordinates d) U (b + L x)) ∈ degree k (coordinates c) U.ncard := by
  induction U, h using Set.Finite.induction_on with
  | empty => simpa [mono] using const_degree (coordinates c) 0 (1:k)
  | @insert v U n f ih =>
    let a := (LinearMap.proj v).comp (d.toLinearMap.comp L)
    have e : (fun x => mono k (coordinates d) (insert v U) (b + L x)) =
        (fun x => castBit k (d b v + a x)) *
          (fun x => mono k (coordinates d) U (b + L x)) := by
      funext x
      have m : v ∈ coordinates d (b + L x) ↔ d b v + a x = 1 := by
        change d (b + L x) v = 1 ↔ _
        rw [map_add]
        rfl
      rcases (show ∀ y : Bit, y = 0 ∨ y = 1 by decide) (d b v + a x) with h|h <;>
        simp [mono,Set.insert_subset_iff,m,h, -map_add]
    rw [e,Set.ncard_insert_of_notMem n f,add_comm]
    exact mul_degree (affine_degree c _ a) ih

end Incidence.Tables.Affine
