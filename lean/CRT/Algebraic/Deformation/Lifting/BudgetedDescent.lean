module

public import CRT.Algebraic.Deformation.Lifting.Descent
public import Mathlib.Data.ENat.Lattice

@[expose] public section

namespace Incidence.Linearized.TwoChart

open scoped ENat

variable {R V₁ V₂ V₀ W₁ W₂ W₀ : Type*} [CommRing R]
  [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
  [AddCommGroup V₀] [Module R V₀] [AddCommGroup W₁] [Module R W₁]
  [AddCommGroup W₂] [Module R W₂] [AddCommGroup W₀] [Module R W₀]
  (T : TwoChart R V₁ V₂ V₀ W₁ W₂ W₀)

abbrev Corrections := LinearMap.ker T.left × LinearMap.ker T.right

/-- Insert actual kernel corrections into the compatible local-pair space. -/
def correctionPair : T.Corrections →ₗ[R] T.LocalPairs :=
  ((LinearMap.ker T.left).subtype.prodMap (LinearMap.ker T.right).subtype).codRestrict _
    (fun d => by
      apply LinearMap.mem_ker.mpr
      change T.targetLeft (T.left d.1.val) + -T.targetRight (T.right d.2.val) = 0
      rw [LinearMap.mem_ker.mp d.1.property, LinearMap.mem_ker.mp d.2.property]
      simp)

@[simp] theorem localTargets_correctionPair (d : T.Corrections) :
    T.localTargets (T.correctionPair d) = 0 :=
  Prod.ext (LinearMap.mem_ker.mp d.1.property) (LinearMap.mem_ker.mp d.2.property)

@[simp] theorem localDifference_correctionPair (d : T.Corrections) :
    T.localDifference (T.correctionPair d) = T.kernelDifference d :=
  Subtype.ext (sub_eq_add_neg ..).symm

/-- A budgeted correction subtracts kernel data from a specified pair of lifts. -/
def Correctable (A : Submodule R T.Corrections) (x : T.LocalPairs) : Prop :=
  ∃ d ∈ A, T.localDifference (x - T.correctionPair d) = 0

def budgetClass (A : Submodule R T.Corrections) :
    T.LocalPairs →ₗ[R] LinearMap.ker T.overlap ⧸ A.map T.kernelDifference :=
  (A.map T.kernelDifference).mkQ.comp T.localDifference

theorem correctable_iff_mem (A : Submodule R T.Corrections) (x : T.LocalPairs) :
    T.Correctable A x ↔ T.localDifference x ∈ A.map T.kernelDifference := by
  simp only [Correctable, Submodule.mem_map, map_sub, localDifference_correctionPair, sub_eq_zero]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem correctable_iff_class_zero (A : Submodule R T.Corrections) (x : T.LocalPairs) :
    T.Correctable A x ↔ T.budgetClass A x = 0 :=
  (T.correctable_iff_mem A x).trans (Submodule.Quotient.mk_eq_zero _).symm

/-- The corrected pair is an actual matching lift of the same targets. -/
theorem corrected_matchingTargets {A : Submodule R T.Corrections} {x : T.LocalPairs}
    (h : T.Correctable A x) :
    ∃ d ∈ A, ∃ z : LinearMap.ker T.localDifference,
      z.val = x - T.correctionPair d ∧ T.matchingTargets z = T.localTargets.rangeRestrict x := by
  obtain ⟨d, hd, hz⟩ := h
  refine ⟨d, hd, ⟨_, LinearMap.mem_ker.mpr hz⟩, rfl, Subtype.ext ?_⟩
  change T.localTargets (x - T.correctionPair d) = T.localTargets x
  simp

def budgetTransition {A B : Submodule R T.Corrections} (h : A ≤ B) :
    (LinearMap.ker T.overlap ⧸ A.map T.kernelDifference) →ₗ[R]
      LinearMap.ker T.overlap ⧸ B.map T.kernelDifference :=
  Submodule.factor (Submodule.map_mono h)

theorem budgetTransition_class {A B : Submodule R T.Corrections} (h : A ≤ B) (x : T.LocalPairs) :
    T.budgetTransition h (T.budgetClass A x) = T.budgetClass B x := rfl

theorem budgetTransition_id (A : Submodule R T.Corrections) :
    T.budgetTransition (le_rfl : A ≤ A) = LinearMap.id :=
  (A.map T.kernelDifference).quot_hom_ext _ _ fun _ => rfl

theorem budgetTransition_comp {A B C : Submodule R T.Corrections} (h : A ≤ B) (k : B ≤ C) :
    (T.budgetTransition k).comp (T.budgetTransition h) = T.budgetTransition (h.trans k) :=
  Submodule.factor_comp (Submodule.map_mono h) (Submodule.map_mono k)

theorem budgetClass_change_mark_iff {A : Submodule R T.Corrections}
    (x : T.LocalPairs) (d : T.Corrections) :
    T.budgetClass A (x + T.correctionPair d) = T.budgetClass A x ↔
      T.kernelDifference d ∈ A.map T.kernelDifference := by
  rw [map_add]
  have he : T.budgetClass A x + T.budgetClass A (T.correctionPair d) = T.budgetClass A x ↔
      T.budgetClass A (T.correctionPair d) = 0 :=
    ⟨fun h => add_left_cancel (h.trans (add_zero _).symm), fun h => by rw [h, add_zero]⟩
  rw [he]
  change Submodule.Quotient.mk (p := A.map T.kernelDifference)
    (T.localDifference (T.correctionPair d)) = 0 ↔ _
  rw [localDifference_correctionPair, Submodule.Quotient.mk_eq_zero]

theorem budgetClass_change_mark {A : Submodule R T.Corrections}
    (x : T.LocalPairs) {d : T.Corrections} (hd : d ∈ A) :
    T.budgetClass A (x + T.correctionPair d) = T.budgetClass A x :=
  (T.budgetClass_change_mark_iff x d).mpr ⟨d, hd, rfl⟩

/-- Two marks on the same actual targets differ by a pair of kernel states. -/
theorem exists_change_mark {x y : T.LocalPairs} (h : T.localTargets x = T.localTargets y) :
    ∃ d : T.Corrections, y = x + T.correctionPair d := by
  have hl := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  change T.left x.val.1 = T.left y.val.1 at hl
  change T.right x.val.2 = T.right y.val.2 at hr
  let dl : LinearMap.ker T.left :=
    ⟨y.val.1 - x.val.1, LinearMap.mem_ker.mpr (by rw [map_sub, hl, sub_self])⟩
  let dr : LinearMap.ker T.right :=
    ⟨y.val.2 - x.val.2, LinearMap.mem_ker.mpr (by rw [map_sub, hr, sub_self])⟩
  refine ⟨(dl, dr), Subtype.ext (Prod.ext ?_ ?_)⟩
  · change y.val.1 = x.val.1 + (y.val.1 - x.val.1)
    abel
  · change y.val.2 = x.val.2 + (y.val.2 - x.val.2)
    abel

/-- Nested additive sublevels need only the larger of the two budgets. -/
theorem correctable_change_mark_max {A : ℕ → Submodule R T.Corrections}
    (hm : Monotone A) {x : T.LocalPairs} {d : T.Corrections} {k l : ℕ}
    (hx : T.Correctable (A k) x) (hd : d ∈ A l) :
    T.Correctable (A (max k l)) (x + T.correctionPair d) := by
  obtain ⟨c, hc, hz⟩ := hx
  refine ⟨c + d, (A (max k l)).add_mem (hm (le_max_left k l) hc)
    (hm (le_max_right k l) hd), ?_⟩
  rw [map_add, add_sub_add_right_eq_sub]
  exact hz

/-- The minimum is infinity if the set of admissible finite corrections is empty. -/
noncomputable def correctionCost (A : ℕ → Submodule R T.Corrections)
    (x : T.LocalPairs) : ℕ∞ :=
  ⨅ k : {k // T.Correctable (A k) x}, (k.val : ℕ∞)

theorem correctionCost_le_iff {A : ℕ → Submodule R T.Corrections} (hm : Monotone A)
    (x : T.LocalPairs) (k : ℕ) :
    T.correctionCost A x ≤ (k : ℕ∞) ↔ T.Correctable (A k) x := by
  constructor
  · intro h
    by_contra hn
    have hl : ((k+1 : ℕ) : ℕ∞) ≤ T.correctionCost A x := by
      apply le_iInf
      intro n
      exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge fun hb => hn
        ((T.correctable_iff_mem _ _).mpr (Submodule.map_mono (hm hb)
          ((T.correctable_iff_mem _ _).mp n.property))))
    have hk : (k : ℕ∞) < ((k+1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self k
    exact (not_le_of_gt hk) (hl.trans h)
  · intro h
    exact iInf_le (fun n : {k // T.Correctable (A k) x} => (n.val : ℕ∞)) ⟨k, h⟩

theorem correctionCost_eq_nat_iff {A : ℕ → Submodule R T.Corrections}
    (hm : Monotone A) (x : T.LocalPairs) (k : ℕ) :
    T.correctionCost A x = (k : ℕ∞) ↔ IsLeast {n | T.Correctable (A n) x} k := by
  constructor
  · intro h
    refine ⟨(T.correctionCost_le_iff hm x k).mp h.le, fun n hn => ?_⟩
    exact ENat.natCast_le_natCast.mp (h.ge.trans ((T.correctionCost_le_iff hm x n).mpr hn))
  · intro h
    apply le_antisymm ((T.correctionCost_le_iff hm x k).mpr h.1)
    exact le_iInf fun n => ENat.natCast_le_natCast.mpr (h.2 n.property)

theorem correctionCost_change_mark_le_max {A : ℕ → Submodule R T.Corrections}
    (hm : Monotone A) {x : T.LocalPairs} {d : T.Corrections} {k l : ℕ}
    (hx : T.correctionCost A x ≤ (k : ℕ∞)) (hd : d ∈ A l) :
    T.correctionCost A (x + T.correctionPair d) ≤ (max k l : ℕ) :=
  (T.correctionCost_le_iff hm _ _).mpr
    (T.correctable_change_mark_max hm ((T.correctionCost_le_iff hm _ _).mp hx) hd)

theorem correctionCost_mono_filtration {A B : ℕ → Submodule R T.Corrections}
    (h : ∀ k, A k ≤ B k) (x : T.LocalPairs) :
    T.correctionCost B x ≤ T.correctionCost A x := by
  apply le_iInf
  rintro ⟨k, d, hd, hd'⟩
  exact iInf_le (fun n : {k // T.Correctable (B k) x} => (n.val : ℕ∞))
    ⟨k, d, h k hd, hd'⟩

theorem correctionCost_eq_top_iff (A : ℕ → Submodule R T.Corrections) (x : T.LocalPairs) :
    T.correctionCost A x = ⊤ ↔ ¬ ∃ k, T.Correctable (A k) x := by
  rw [correctionCost, ENat.iInf_natCast_eq_top]
  exact ⟨fun h ⟨k, hk⟩ => h.false ⟨k, hk⟩, fun h => ⟨fun k => h ⟨k.val, k.property⟩⟩⟩

theorem exists_correctable_iff_connecting_zero {A : ℕ → Submodule R T.Corrections}
    (hex : ∀ d, ∃ k, d ∈ A k) (x : T.LocalPairs) :
    (∃ k, T.Correctable (A k) x) ↔ T.connecting (T.localTargets.rangeRestrict x) = 0 := by
  change _ ↔ T.connecting ⟨T.localTargets x, LinearMap.mem_range_self _ _⟩ = 0
  rw [T.connecting_apply]
  change _ ↔ Submodule.Quotient.mk (p := LinearMap.range T.kernelDifference) (T.localDifference x) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨d, _, hd⟩ := (T.correctable_iff_mem _ _).mp hk
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    obtain ⟨k, hk⟩ := hex d
    exact ⟨k, (T.correctable_iff_mem _ _).mpr ⟨d, hk, hd⟩⟩

/-- An overlap map fixing every correction induces an endomorphism at
each budget. The actual local-state square is checked by the application. -/
def budgetOverlapEnd (A : Submodule R T.Corrections)
    (L : LinearMap.ker T.overlap →ₗ[R] LinearMap.ker T.overlap)
    (h : ∀ d, L (T.kernelDifference d) = T.kernelDifference d) :
    (LinearMap.ker T.overlap ⧸ A.map T.kernelDifference) →ₗ[R]
      LinearMap.ker T.overlap ⧸ A.map T.kernelDifference :=
  (A.map T.kernelDifference).mapQ _ L (fun x hx => by
    obtain ⟨d, hd, rfl⟩ := Submodule.mem_map.mp hx
    change L (T.kernelDifference d) ∈ A.map T.kernelDifference
    rw [h]
    exact Submodule.mem_map.mpr ⟨d, hd, rfl⟩)

theorem budgetOverlapEnd_apply (A : Submodule R T.Corrections)
    (L : LinearMap.ker T.overlap →ₗ[R] LinearMap.ker T.overlap)
    (h : ∀ d, L (T.kernelDifference d) = T.kernelDifference d) (x : T.LocalPairs) :
    T.budgetOverlapEnd A L h (T.budgetClass A x) =
      (A.map T.kernelDifference).mkQ (L (T.localDifference x)) := rfl

theorem budgetOverlapEnd_transition {A B : Submodule R T.Corrections} (hab : A ≤ B)
    (L : LinearMap.ker T.overlap →ₗ[R] LinearMap.ker T.overlap)
    (h : ∀ d, L (T.kernelDifference d) = T.kernelDifference d) :
    (T.budgetTransition hab).comp (T.budgetOverlapEnd A L h) =
      (T.budgetOverlapEnd B L h).comp (T.budgetTransition hab) :=
  (A.map T.kernelDifference).quot_hom_ext _ _ fun _ => rfl

variable {Q : Type*} [AddCommGroup Q] [Module R Q]

noncomputable def obstructionEquiv (read : LinearMap.ker T.overlap →ₗ[R] Q)
    (h : LinearMap.range T.kernelDifference = LinearMap.ker read)
    (hs : Function.Surjective read) :
    (LinearMap.ker T.overlap ⧸ LinearMap.range T.kernelDifference) ≃ₗ[R] Q :=
  (Submodule.quotEquivOfEq _ _ h).trans (read.quotKerEquivOfSurjective hs)

theorem obstructionEquiv_connecting (read : LinearMap.ker T.overlap →ₗ[R] Q)
    (h : LinearMap.range T.kernelDifference = LinearMap.ker read)
    (hs : Function.Surjective read) (x : T.LocalPairs) :
    T.obstructionEquiv read h hs (T.connecting (T.localTargets.rangeRestrict x)) =
      read (T.localDifference x) := by
  have hc := T.connecting_apply x
  change T.connecting (T.localTargets.rangeRestrict x) = _ at hc
  rw [hc]
  change T.obstructionEquiv read h hs (Submodule.Quotient.mk _) = _
  unfold obstructionEquiv
  rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

end Incidence.Linearized.TwoChart
