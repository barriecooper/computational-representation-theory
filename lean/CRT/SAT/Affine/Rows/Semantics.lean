module

public import CRT.SAT.Affine.Rows.Witness

@[expose] public section

namespace Incidence.AffineRows

open AffineGraph
open AffineSummary (IsAffine bitEquiv bit_xor)

private theorem xor_cross (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem and_xor (a b c : Bool) :
    (a && (b ^^ c)) = ((a && b) ^^ (a && c)) := by
  cases a <;> cases b <;> cases c <;> decide

theorem Row.eval_xor (r : Row k) (x y : Bits k) :
    r.eval (fun i => x i ^^ y i) = (r.eval x ^^ r.eval y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [eval_succ]
    rw [show restrict (fun i => x i ^^ y i) =
      (fun i => restrict x i ^^ restrict y i) from rfl, ih, and_xor]
    exact xor_cross _ _ _ _

def Row.linear (r : Row k) : (Fin k → F₂) →ₗ[F₂] F₂ where
  toFun x := bitEquiv (r.eval (bitEquiv.symm ∘ x))
  map_add' x y := by
    have hx : bitEquiv.symm ∘ (x + y) =
        (fun i => bitEquiv.symm (x i) ^^ bitEquiv.symm (y i)) := by
      funext i
      apply bitEquiv.injective
      simp only [Function.comp_apply, Pi.add_apply, Equiv.apply_symm_apply, bit_xor]
    rw [hx, r.eval_xor, bit_xor]
    rfl
  map_smul' c x := by
    obtain ⟨b, rfl⟩ := bitEquiv.surjective c
    cases b
    · change bitEquiv (r.eval (bitEquiv.symm ∘ ((0 : F₂) • x))) =
        (0 : F₂) • bitEquiv (r.eval (bitEquiv.symm ∘ x))
      rw [zero_smul, zero_smul]
      exact congrArg bitEquiv (r.eval_zero)
    · change bitEquiv (r.eval (bitEquiv.symm ∘ ((1 : F₂) • x))) =
        (1 : F₂) • bitEquiv (r.eval (bitEquiv.symm ∘ x))
      rw [one_smul, one_smul]

theorem Row.affine (r : Row k) : IsAffine (fun x : Fin k → F₂ => r.Holds (bitEquiv.symm ∘ x)) := by
  have singleton : IsAffine (fun x : F₂ => x = bitEquiv r.rhs) := by
    refine Or.inr ⟨bitEquiv r.rhs, ⊥, fun x => ?_⟩
    rw [Submodule.mem_bot, sub_eq_zero]
  have h := singleton.preimage r.linear
  change IsAffine (fun x => bitEquiv (r.eval (bitEquiv.symm ∘ x)) = bitEquiv r.rhs) at h
  simpa only [Equiv.apply_eq_iff_eq, Holds] using h

theorem rows_affine (rs : Rows k) : IsAffine (fun x : Fin k → F₂ => Holds rs (bitEquiv.symm ∘ x)) := by
  induction rs with
  | nil =>
    exact Or.inr ⟨0, ⊤, fun _ => by simp [Holds]⟩
  | cons r rs ih =>
    simpa only [Holds, List.forall_mem_cons] using r.affine.inter ih

theorem summary_affine (s : Option (Rows k)) :
    IsAffine (fun x : Fin k → F₂ => Accepts s (bitEquiv.symm ∘ x)) := by
  cases s with
  | none => exact Or.inl (fun _ h => h)
  | some rs => exact rows_affine rs

end Incidence.AffineRows
